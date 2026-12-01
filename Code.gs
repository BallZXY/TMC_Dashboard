// Universal Dynamic Google Sheets Dashboard Engine (High-Performance Edition for 5,000+ Row Sheets)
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
    return true;
  }
  if (!isWrite && props.getProperty("TMC_REQUIRE_READ_TOKEN") !== "true") {
    return true;
  }
  return constantTimeEqual_(String(providedToken || "").trim(), expectedToken);
}

// Fast bottom-up scan using raw getValues() on key columns so pre-formatted/formula template rows (e.g. 50,000 rows) are skipped
function findSubstantiveLastRow_(sheet, maxRow, maxCol) {
  if (maxRow <= 1 || maxCol <= 0) return maxRow;
  const checkCols = Math.min(maxCol, 8);
  const sample = sheet.getRange(1, 1, maxRow, checkCols).getValues();

  // If multiple columns exist, find last row where any detail column (col 2..8) is non-empty (ignores pre-filled running numbers in col 1)
  if (checkCols >= 2) {
    for (let r = sample.length - 1; r >= 1; r--) {
      const row = sample[r];
      for (let c = 1; c < checkCols; c++) {
        const v = row[c];
        if (v !== "" && v !== null && v !== undefined && v !== "-") {
          return r + 1;
        }
      }
    }
  }

  // Fallback: check column 1 as well
  for (let r = sample.length - 1; r >= 1; r--) {
    const v0 = sample[r][0];
    if (v0 !== "" && v0 !== null && v0 !== undefined) {
      return r + 1;
    }
  }
  return 1;
}

function deduplicateHeaders_(rawHeaders) {
  const headers = [];
  const seen = {};
  for (let idx = 0; idx < rawHeaders.length; idx++) {
    let clean = String(rawHeaders[idx] || "").replace(/\s+/g, " ").trim();
    if (!clean) clean = "Column_" + (idx + 1);
    if (seen[clean]) {
      seen[clean] += 1;
      clean = clean + "_" + seen[clean];
    } else {
      seen[clean] = 1;
    }
    headers.push(clean);
  }
  return headers;
}

function doGet(e) {
  try {
    const providedToken = (e && e.parameter && e.parameter.apiToken) ? String(e.parameter.apiToken) : "";
    if (!isAuthorizedRequest_(providedToken, false)) {
      return jsonResponse_({ status: "error", code: "UNAUTHORIZED", message: "Unauthorized request (API Token ไม่ตรงกัน)" });
    }

    const ss = SpreadsheetApp.getActiveSpreadsheet();
    const allSheets = ss.getSheets();
    const sheetNames = allSheets.map(function (s) { return s.getName(); });

    const requestedSheet = (e && e.parameter && e.parameter.sheet) ? String(e.parameter.sheet).slice(0, 120) : "";
    let sheet = requestedSheet ? ss.getSheetByName(requestedSheet) : allSheets[0];
    if (!sheet) sheet = allSheets[0];

    const sheetLastRow = sheet.getLastRow();
    const sheetLastCol = Math.min(sheet.getLastColumn(), 100);

    if (sheetLastRow === 0 || sheetLastCol === 0) {
      return jsonResponse_({
        status: "success",
        sheetName: sheet.getName(),
        availableSheets: sheetNames,
        headers: [],
        rows: [],
        updatedAt: new Date().toISOString()
      });
    }

    const effectiveLastRow = findSubstantiveLastRow_(sheet, sheetLastRow, sheetLastCol);
    const values = sheet.getRange(1, 1, effectiveLastRow, sheetLastCol).getDisplayValues();

    // Trim trailing completely-empty columns
    let effectiveColCount = sheetLastCol;
    while (effectiveColCount > 1 && String(values[0][effectiveColCount - 1] || "").trim() === "") {
      let hasAny = false;
      for (let checkR = 1; checkR < values.length; checkR++) {
        if (String(values[checkR][effectiveColCount - 1] || "").trim() !== "") {
          hasAny = true;
          break;
        }
      }
      if (hasAny) break;
      effectiveColCount--;
    }

    const headers = deduplicateHeaders_(values[0].slice(0, effectiveColCount));

    // Compact 2D array format: [sheetRowNumber, col1, col2, ...] -> ~75% smaller JSON & 5x faster than object arrays!
    const compactRows = [];
    for (let r = 1; r < values.length; r++) {
      const rowVals = values[r];
      let hasAnyValue = false;
      const outRow = [r + 1];
      for (let c = 0; c < effectiveColCount; c++) {
        const cellVal = rowVals[c] !== undefined ? rowVals[c] : "";
        if (!hasAnyValue && cellVal !== "" && String(cellVal).trim() !== "") {
          hasAnyValue = true;
        }
        outRow.push(cellVal);
      }
      if (hasAnyValue) {
        compactRows.push(outRow);
      }
    }

    return jsonResponse_({
      status: "success",
      format: "compact_v1",
      sheetName: sheet.getName(),
      availableSheets: sheetNames,
      headers: headers,
      rows: compactRows,
      updatedAt: new Date().toISOString()
    });
  } catch (err) {
    console.error("doGet failed:", err);
    return jsonResponse_({ status: "error", message: "Apps Script error: " + (err && err.message ? err.message : String(err)) });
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

    // Read ONLY Row 1 headers instead of the entire spreadsheet!
    const lastCol = Math.max(0, sheet.getLastColumn());
    const rawHeaders = lastCol > 0 ? sheet.getRange(1, 1, 1, lastCol).getDisplayValues()[0] : [];
    const headers = rawHeaders.length > 0 ? deduplicateHeaders_(rawHeaders) : [];

    if (action === "addRow") {
      let targetHeaders = headers;
      if (targetHeaders.length === 0) {
        targetHeaders = Object.keys(payload)
          .filter(function (k) { return !k.startsWith("_") && k !== "__proto__" && k !== "constructor" && k !== "prototype"; })
          .map(function (k) { return sanitizeSpreadsheetCell_(k); });
        sheet.appendRow(targetHeaders);
      }
      const newRow = targetHeaders.map(function (h) { return formatCellVal_(payload[h]); });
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
      if (Number.isInteger(rowIndex) && rowIndex >= 2 && rowIndex <= sheet.getLastRow() && headers.length > 0) {
        const updatedRow = headers.map(function (h) { return formatCellVal_(payload[h]); });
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
