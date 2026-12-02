import {
  fetchWithTimeout,
  getOrCreateSecurityConfig,
  jsonSecurityResponse,
  parseAllowedSheetTarget,
  readSession,
  sanitizeSpreadsheetValue,
  saveSecurityConfig
} from "./_lib/security.js";

const WRITE_ACTIONS = new Set(["addRow", "updateCell", "updateRow", "deleteRow"]);

function sanitizePayloadObject(rawPayload: unknown): Record<string, unknown> {
  if (!rawPayload || typeof rawPayload !== "object") return {};
  const src = rawPayload as Record<string, unknown>;
  const clean: Record<string, unknown> = {};
  for (const [key, val] of Object.entries(src)) {
    if (key === "__proto__" || key === "constructor" || key === "prototype") continue;
    if (key === "_rowIndex") {
      clean._rowIndex = Number(val);
    } else if (key === "column") {
      clean.column = String(val ?? "").slice(0, 200);
    } else {
      clean[key] = sanitizeSpreadsheetValue(val);
    }
  }
  return clean;
}

export async function GET(req: Request): Promise<Response> {
  try {
    const cfg = await getOrCreateSecurityConfig();
    const session = readSession(req, cfg);
    if (!session || !session.auth) {
      return jsonSecurityResponse({ status: "error", message: "Unauthorized session" }, 401);
    }

    const reqUrl = new URL(req.url);
    const requestedTab = (reqUrl.searchParams.get("sheet") || cfg.tabName || "").trim();
    const target = parseAllowedSheetTarget(cfg.sourceUrl, requestedTab);

    if (target.mode === "invalid") {
      return jsonSecurityResponse({ status: "error", message: "No valid Google Sheet configured" }, 400);
    }

    if (target.mode === "apps_script") {
      const execUrl = new URL(target.execUrl);
      execUrl.searchParams.set("t", String(Date.now()));
      if (target.tabName) {
        execUrl.searchParams.set("sheet", target.tabName);
      }
      const apiToken = cfg.appsScriptToken || process.env.TMC_GSHEET_API_TOKEN || "";
      if (apiToken) {
        execUrl.searchParams.set("apiToken", apiToken);
      }

      const controller = new AbortController();
      const abortTimer = setTimeout(() => controller.abort(), 90000);
      let upstream: Response;
      let rawText = "";
      try {
        upstream = await fetch(execUrl.toString(), { redirect: "follow", signal: controller.signal });
        rawText = await upstream.text();
      } catch (fetchErr) {
        clearTimeout(abortTimer);
        console.error("Apps Script upstream fetch failed:", fetchErr);
        const isTimeout = fetchErr instanceof Error && fetchErr.name === "AbortError";
        return jsonSecurityResponse(
          {
            status: "error",
            message: isTimeout
              ? "Apps Script ตอบกลับช้าเกิน 90 วินาที (ชีตใหญ่เกินไป) กรุณาอัปเดต Code.gs เวอร์ชันใหม่แล้ว Deploy ใหม่ หรือใช้ลิงก์ Google Sheet โดยตรง"
              : "ไม่สามารถติดต่อ Apps Script ได้"
          },
          504
        );
      }
      clearTimeout(abortTimer);
      let json: Record<string, unknown>;
      try {
        json = JSON.parse(rawText) as Record<string, unknown>;
      } catch {
        return jsonSecurityResponse(
          {
            status: "error",
            message: "Apps Script ไม่ได้ส่งข้อมูล JSON กลับมา กรุณาตรวจสอบว่า Deploy Web App ตั้งค่า Who has access เป็น Anyone แล้ว"
          },
          502
        );
      }
      return jsonSecurityResponse({ ...json, mode: "apps_script", sharedViewConfig: cfg.sharedViewConfig || null });
    }

    if (target.mode === "public_csv") {
      let csvUrl = `https://docs.google.com/spreadsheets/d/e/${encodeURIComponent(target.pubId)}/pub?output=csv&t=${Date.now()}`;
      if (target.gid) {
        csvUrl += `&gid=${encodeURIComponent(target.gid)}`;
      }
      const upstream = await fetchWithTimeout(csvUrl, { redirect: "follow" }, 45000);
      const csvRaw = await upstream.text();
      if (!upstream.ok || csvRaw.trimStart().startsWith("<!DOCTYPE html") || csvRaw.trimStart().startsWith("<html")) {
        return jsonSecurityResponse(
          {
            status: "error",
            message: "ไม่สามารถอ่านลิงก์ Publish to Web ได้ กรุณาตรวจสอบการตั้งค่าเผยแพร่ของ Google Sheet"
          },
          400
        );
      }
      return jsonSecurityResponse({ status: "success", mode: "public_csv", csvRaw, sharedViewConfig: cfg.sharedViewConfig || null });
    }

    // public_gviz
    const buildGvizUrl = (useTabName: boolean) => {
      let url = `https://docs.google.com/spreadsheets/d/${encodeURIComponent(target.spreadsheetId)}/gviz/tq?tqx=out:json&t=${Date.now()}`;
      if (useTabName && target.tabName) {
        url += `&sheet=${encodeURIComponent(target.tabName)}`;
      } else if (target.gid) {
        url += `&gid=${encodeURIComponent(target.gid)}`;
      }
      return url;
    };

    let upstream = await fetchWithTimeout(buildGvizUrl(true), { redirect: "follow" }, 45000);
    let gvizRaw = await upstream.text();

    if (target.tabName && (!upstream.ok || !gvizRaw.includes("google.visualization.Query.setResponse") || gvizRaw.includes('"status":"error"'))) {
      upstream = await fetchWithTimeout(buildGvizUrl(false), { redirect: "follow" }, 45000);
      gvizRaw = await upstream.text();
    }

    if (!upstream.ok || !gvizRaw.includes("google.visualization.Query.setResponse")) {
      return jsonSecurityResponse(
        {
          status: "error",
          message: "ไม่สามารถอ่าน Google Sheet ได้ กรุณาเปิดแชร์ไฟล์เป็น 'ทุกคนที่มีลิงก์ (Anyone with the link)'"
        },
        400
      );
    }

    return jsonSecurityResponse({ status: "success", mode: "public_gviz", gvizRaw, sharedViewConfig: cfg.sharedViewConfig || null });
  } catch (err) {
    console.error("Sheets GET proxy error:", err);
    return jsonSecurityResponse({ status: "error", message: "Internal server error" }, 500);
  }
}

export async function POST(req: Request): Promise<Response> {
  try {
    const cfg = await getOrCreateSecurityConfig();
    const session = readSession(req, cfg);
    if (!session || !session.auth) {
      return jsonSecurityResponse({ status: "error", message: "Unauthorized session" }, 401);
    }

    let body: Record<string, unknown> = {};
    try {
      body = (await req.json()) as Record<string, unknown>;
    } catch {
      return jsonSecurityResponse({ status: "error", message: "Invalid JSON body" }, 400);
    }

    const action = String(body.action || "");

    if (action === "saveViewConfig") {
      if (!session.admin) {
        return jsonSecurityResponse(
          { status: "error", message: "เฉพาะโหมด Admin เท่านั้นที่บันทึกการตั้งค่าหน้าเว็บส่วนกลางได้" },
          403
        );
      }
      const rawCfg = (body.viewConfig && typeof body.viewConfig === "object")
        ? (body.viewConfig as Record<string, unknown>)
        : {};
      const cleanCards = Array.isArray(rawCfg.customCardConfigs)
        ? rawCfg.customCardConfigs.slice(0, 20).map((item) => {
            const obj = (item && typeof item === "object") ? (item as Record<string, unknown>) : {};
            return {
              col: String(obj.col ?? "").slice(0, 120),
              val: String(obj.val ?? "").slice(0, 200)
            };
          })
        : null;
      const rawUrgent = (rawCfg.urgentRuleConfig && typeof rawCfg.urgentRuleConfig === "object")
        ? (rawCfg.urgentRuleConfig as Record<string, unknown>)
        : {};
      const cleanCols = Array.isArray(rawCfg.visibleTableHeaders)
        ? rawCfg.visibleTableHeaders.map((c) => String(c ?? "").slice(0, 120)).filter(Boolean).slice(0, 100)
        : [];
      const nextShared = {
        activeTab: String(rawCfg.activeTab ?? cfg.tabName ?? "").slice(0, 120),
        selectedGroupCol: String(rawCfg.selectedGroupCol ?? "").slice(0, 120),
        customCardConfigs: cleanCards,
        urgentRuleConfig: {
          col: String(rawUrgent.col ?? "__AUTO__").slice(0, 120),
          val: String(rawUrgent.val ?? "__AUTO__").slice(0, 200)
        },
        visibleTableHeaders: cleanCols,
        rowCutoffLimit: Math.max(0, Math.min(1000000, Number(rawCfg.rowCutoffLimit) || 0)),
        rowCutoffBaselineFilled: Math.max(0, Math.min(1000000, Number(rawCfg.rowCutoffBaselineFilled) || 0)),
        hideTemplateBlanks: rawCfg.hideTemplateBlanks !== false,
        updatedAt: new Date().toISOString()
      };
      if (nextShared.activeTab) {
        cfg.tabName = nextShared.activeTab;
      }
      cfg.sharedViewConfig = nextShared;
      await saveSecurityConfig(cfg);
      return jsonSecurityResponse({ status: "ok", sharedViewConfig: cfg.sharedViewConfig });
    }

    if (action === "saveConnection") {
      if (!session.admin) {
        return jsonSecurityResponse(
          { status: "error", message: "เฉพาะโหมด Admin เท่านั้นที่ตั้งค่าหรือเปลี่ยนการเชื่อมต่อ Google Sheet ได้" },
          403
        );
      }
      const rawUrl = String(body.sourceUrl || "").trim();
      const tabName = String(body.tabName || "").trim().slice(0, 120);
      const apiTokenInput = typeof body.apiToken === "string" ? body.apiToken.trim() : "";

      const effectiveUrl = (rawUrl && !rawUrl.includes("***") && !rawUrl.includes(".../edit") && !rawUrl.includes(".../pub"))
        ? rawUrl
        : cfg.sourceUrl;

      const parsed = parseAllowedSheetTarget(effectiveUrl, tabName);
      if (parsed.mode === "invalid") {
        return jsonSecurityResponse(
          { status: "error", message: "ลิงก์ไม่ถูกต้อง รองรับเฉพาะ Google Sheet หรือ Apps Script Web App (HTTPS)" },
          400
        );
      }

      if (apiTokenInput && !session.admin && cfg.appsScriptToken) {
        return jsonSecurityResponse(
          { status: "error", message: "เฉพาะโหมด Admin เท่านั้นที่แก้ไข API Token ได้" },
          403
        );
      }

      cfg.sourceUrl = effectiveUrl;
      cfg.tabName = tabName;
      if (apiTokenInput === "__CLEAR__") {
        if (!session.admin) {
          return jsonSecurityResponse({ status: "error", message: "Admin required" }, 403);
        }
        cfg.appsScriptToken = "";
      } else if (apiTokenInput) {
        cfg.appsScriptToken = apiTokenInput;
      }
      await saveSecurityConfig(cfg);

      return jsonSecurityResponse({
        status: "ok",
        sheetMode: parsed.mode,
        savedTabName: cfg.tabName,
        hasApiToken: Boolean(cfg.appsScriptToken || process.env.TMC_GSHEET_API_TOKEN)
      });
    }

    if (action === "disconnectConnection") {
      if (!session.admin) {
        return jsonSecurityResponse(
          { status: "error", message: "เฉพาะโหมด Admin เท่านั้นที่ยกเลิกการเชื่อมต่อ Google Sheet ได้" },
          403
        );
      }
      cfg.sourceUrl = "";
      cfg.tabName = "";
      await saveSecurityConfig(cfg);
      return jsonSecurityResponse({ status: "ok" });
    }

    if (!WRITE_ACTIONS.has(action)) {
      return jsonSecurityResponse({ status: "error", message: "Unsupported action" }, 400);
    }

    if (!session.admin) {
      return jsonSecurityResponse(
        { status: "error", message: "ปฏิเสธการเข้าถึง: ต้องเปิดโหมดผู้ดูแลระบบ (Admin Mode) ก่อนแก้ไขข้อมูล" },
        403
      );
    }

    const sheetName = String(body.sheetName || cfg.tabName || "").trim().slice(0, 120);
    const target = parseAllowedSheetTarget(cfg.sourceUrl, sheetName);
    if (target.mode !== "apps_script") {
      return jsonSecurityResponse(
        { status: "error", message: "การบันทึกกลับลง Sheet ต้องเชื่อมต่อผ่าน Google Apps Script Web App URL" },
        400
      );
    }

    const sanitizedPayload = sanitizePayloadObject(body.payload);
    const apiToken = cfg.appsScriptToken || process.env.TMC_GSHEET_API_TOKEN || "";

    const upstream = await fetchWithTimeout(target.execUrl, {
      method: "POST",
      redirect: "follow",
      headers: { "Content-Type": "text/plain;charset=utf-8" },
      body: JSON.stringify({
        action,
        sheetName,
        payload: sanitizedPayload,
        ...(apiToken ? { apiToken } : {})
      })
    }, 60000);

    let upstreamResult: Record<string, unknown> = { status: "ok" };
    try {
      upstreamResult = (await upstream.json()) as Record<string, unknown>;
    } catch {
      if (!upstream.ok) {
        upstreamResult = { status: "error", message: "Upstream Apps Script request failed" };
      }
    }

    if (upstreamResult.status === "error") {
      return jsonSecurityResponse(
        { status: "error", message: String(upstreamResult.message || "Sheet update rejected") },
        400
      );
    }

    return jsonSecurityResponse({ status: "ok", action });
  } catch (err) {
    console.error("Sheets POST proxy error:", err);
    return jsonSecurityResponse({ status: "error", message: "Internal server error" }, 500);
  }
}
