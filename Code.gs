// Universal Dynamic Google Sheets Dashboard Engine
// Security Configuration (Google Apps Script Editor -> Project Settings -> Script Properties):
//   - TMC_API_TOKEN          : Secret token required on every write/delete (doPost) request
//   - TMC_REQUIRE_READ_TOKEN : Set to "true" to also require apiToken on read (doGet) requests

function constantTimeEqual_(a, b) {
  const strA = String(a || "");
  const strB = String(b || "");
  if (!strB || strA.length !== strB.length) return false;
  let diff = 0;
  for (let i = 0; i < strA.length; i++) {
    diff |= strA.charCodeAt(i) ^ strB.charCodeAt(i);
  }
  return diff === 0;
}

function isAuthorizedRequest_(providedToken, isWrite) {
  const props = PropertiesService.getScriptProperties();
  const expectedToken = String(props.getProperty("TMC_API_TOKEN") || "").trim();
  if (!expectedToken) {
    // Allow legacy operation until TMC_API_TOKEN is configured in Script Properties
    return true;
  }
  if (!isWrite && props.getProperty("TMC_REQUIRE_READ_TOKEN") !== "true") {
    return true;
  }
  return constantTimeEqual_(String(providedToken || "").trim(), expectedToken);
}

function doGet(e) {
  const lock = LockService.getScriptLock();
  lock.tryLock(5000);
  try {
    const providedToken = (e && e.parameter && e.parameter.apiToken) ? String(e.parameter.apiToken) : "";
    if (!isAuthorizedRequest_(providedToken, false)) {
      return jsonResponse_({ status: "error", code: "UNAUTHORIZED", message: "Unauthorized request" });
    }

    const ss = SpreadsheetApp.getActiveSpreadsheet();
    const allSheets = ss.getSheets();
    const sheetNames = allSheets.map(s => s.getName());

    const requestedSheet = (e && e.parameter && e.parameter.sheet) ? String(e.parameter.sheet).slice(0, 120) : "";
    let sheet = requestedSheet ? ss.getSheetByName(requestedSheet) : allSheets[0];
    if (!sheet) sheet = allSheets[0];

    const values = sheet.getDataRange().getDisplayValues();
    if (!values || values.length === 0) {
      return jsonResponse_({
        status: "success",
        sheetName: sheet.getName(),
        availableSheets: sheetNames,
        headers: [],
        data: [],
        updatedAt: new Date().toISOString()
      });
    }

    const rawHeaders = values[0];
    const headers = [];
    const seen = {};
    rawHeaders.forEach((h, idx) => {
      let clean = String(h || "").trim();
      if (!clean) clean = "Column_" + (idx + 1);
      if (seen[clean]) {
        seen[clean] += 1;
        clean = clean + "_" + seen[clean];
      } else {
        seen[clean] = 1;
      }
      headers.push(clean);
    });

    const data = [];
    for (let r = 1; r < values.length; r++) {
      const rowVals = values[r];
      const hasAnyValue = rowVals.some(cell => String(cell || "").trim() !== "");
      if (!hasAnyValue) continue;

      let obj = { _rowIndex: r + 1 };
      headers.forEach((h, cIdx) => {
        obj[h] = rowVals[cIdx] !== undefined ? rowVals[cIdx] : "";
      });
      data.push(obj);
    }

    return jsonResponse_({
      status: "success",
      sheetName: sheet.getName(),
      availableSheets: sheetNames,
      headers: headers,
      data: data,
      updatedAt: new Date().toISOString()
    });
  } catch (err) {
    console.error("doGet failed:", err);
    return jsonResponse_({ status: "error", message: "Request processing failed" });
  } finally {
    lock.releaseLock();
  }
}

function doPost(e) {
  const lock = LockService.getScriptLock();
  lock.waitLock(10000);
  try {
    if (!e || !e.postData || typeof e.postData.contents !== "string") {
      return jsonResponse_({ status: "error", message: "Invalid request payload" });
    }

    const body = JSON.parse(e.postData.contents);
    if (!isAuthorizedRequest_(body && body.apiToken, true)) {
      return jsonResponse_({ status: "error", code: "UNAUTHORIZED", message: "Unauthorized request" });
    }

    const action = String((body && body.action) || "");
    const allowedActions = { addRow: true, updateCell: true, updateRow: true, deleteRow: true };
    if (!allowedActions[action]) {
      return jsonResponse_({ status: "error", message: "Unsupported action" });
    }

    const ss = SpreadsheetApp.getActiveSpreadsheet();
    const sheetName = body.sheetName ? String(body.sheetName).slice(0, 120) : "";
    const payload = (body.payload && typeof body.payload === "object") ? body.payload : {};

    let sheet = sheetName ? ss.getSheetByName(sheetName) : ss.getSheets()[0];
    if (!sheet) sheet = ss.getSheets()[0];

    const values = sheet.getDataRange().getDisplayValues();
    const rawHeaders = values.length > 0 ? values[0] : [];
    const headers = rawHeaders.map((h, idx) => String(h || "").trim() || ("Column_" + (idx + 1)));

    if (action === "addRow") {
      let targetHeaders = headers;
      if (targetHeaders.length === 0) {
        targetHeaders = Object.keys(payload)
          .filter(k => !k.startsWith("_") && k !== "__proto__" && k !== "constructor" && k !== "prototype")
          .map(k => sanitizeSpreadsheetCell_(k));
        sheet.appendRow(targetHeaders);
      }
      const newRow = targetHeaders.map(h => formatCellVal_(payload[h]));
      sheet.appendRow(newRow);
      return jsonResponse_({ status: "ok", action: "addRow" });
    }

    if (action === "updateCell") {
      const rowIndex = Number(payload._rowIndex);
      const colName = String(payload.column || "");
      const colIndex = headers.indexOf(colName);
      if (Number.isInteger(rowIndex) && rowIndex >= 2 && rowIndex <= sheet.getLastRow() && colIndex !== -1) {
        sheet.getRange(rowIndex, colIndex + 1).setValue(formatCellVal_(payload.value));
        return jsonResponse_({ status: "ok", action: "updateCell" });
      }
      return jsonResponse_({ status: "error", message: "Invalid row or column" });
    }

    if (action === "updateRow") {
      const rowIndex = Number(payload._rowIndex);
      if (Number.isInteger(rowIndex) && rowIndex >= 2 && rowIndex <= sheet.getLastRow()) {
        const updatedRow = headers.map(h => formatCellVal_(payload[h]));
        sheet.getRange(rowIndex, 1, 1, headers.length).setValues([updatedRow]);
        return jsonResponse_({ status: "ok", action: "updateRow" });
      }
      return jsonResponse_({ status: "error", message: "Row not found" });
    }

    if (action === "deleteRow") {
      const rowIndex = Number(payload._rowIndex);
      if (Number.isInteger(rowIndex) && rowIndex >= 2 && rowIndex <= sheet.getLastRow()) {
        sheet.deleteRow(rowIndex);
        return jsonResponse_({ status: "ok", action: "deleteRow" });
      }
      return jsonResponse_({ status: "error", message: "Row not found" });
    }

    return jsonResponse_({ status: "error", message: "Unsupported action" });
  } catch (err) {
    console.error("doPost failed:", err);
    return jsonResponse_({ status: "error", message: "Request processing failed" });
  } finally {
    lock.releaseLock();
  }
}

function sanitizeSpreadsheetCell_(rawStr) {
  const str = String(rawStr ?? "");
  if (!str) return "";
  if (/^\d{4}-\d{2}-\d{2}$/.test(str)) return "'" + str;
  const trimmed = str.trim();
  // Preserve plain numeric readings (e.g. -0.05, +1.2, -10%) while neutralizing formula prefixes
  if (/^[-+]?\d+(\.\d+)?%?$/.test(trimmed)) return str;
  if (/^[\t\r\n]/.test(str) || /^[=+\-@]/.test(trimmed)) {
    return "'" + str;
  }
  return str;
}

function formatCellVal_(val) {
  if (val === undefined || val === null) return "";
  return sanitizeSpreadsheetCell_(String(val));
}

function jsonResponse_(obj) {
  return ContentService.createTextOutput(JSON.stringify(obj))
    .setMimeType(ContentService.MimeType.JSON);
}
