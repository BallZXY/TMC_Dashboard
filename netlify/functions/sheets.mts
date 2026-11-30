import type { Context } from "@netlify/functions";
import {
  getOrCreateSecurityConfig,
  jsonSecurityResponse,
  parseAllowedSheetTarget,
  readSession,
  sanitizeSpreadsheetValue,
  saveSecurityConfig
} from "../lib/security.mts";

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

export default async (req: Request, _context: Context) => {
  try {
    const cfg = await getOrCreateSecurityConfig();
    const session = readSession(req, cfg);
    if (!session || !session.auth) {
      return jsonSecurityResponse({ status: "error", message: "Unauthorized session" }, 401);
    }

    if (req.method === "GET") {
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
        const apiToken = cfg.appsScriptToken || Netlify.env.get("TMC_GSHEET_API_TOKEN") || "";
        if (apiToken) {
          execUrl.searchParams.set("apiToken", apiToken);
        }

        const upstream = await fetch(execUrl.toString(), { redirect: "follow" });
        const json = (await upstream.json()) as Record<string, unknown>;
        return jsonSecurityResponse({ ...json, mode: "apps_script" });
      }

      // public_gviz
      let gvizUrl = `https://docs.google.com/spreadsheets/d/${encodeURIComponent(target.spreadsheetId)}/gviz/tq?tqx=out:json&t=${Date.now()}`;
      if (target.tabName) {
        gvizUrl += `&sheet=${encodeURIComponent(target.tabName)}`;
      } else if (target.gid) {
        gvizUrl += `&gid=${encodeURIComponent(target.gid)}`;
      }
      const upstream = await fetch(gvizUrl);
      const gvizRaw = await upstream.text();
      return jsonSecurityResponse({ status: "success", mode: "public_gviz", gvizRaw });
    }

    if (req.method !== "POST") {
      return jsonSecurityResponse({ status: "error", message: "Method not allowed" }, 405);
    }

    let body: Record<string, unknown> = {};
    try {
      body = (await req.json()) as Record<string, unknown>;
    } catch {
      return jsonSecurityResponse({ status: "error", message: "Invalid JSON body" }, 400);
    }

    const action = String(body.action || "");

    if (action === "saveConnection") {
      const rawUrl = String(body.sourceUrl || "").trim();
      const tabName = String(body.tabName || "").trim().slice(0, 120);
      const apiTokenInput = typeof body.apiToken === "string" ? body.apiToken.trim() : "";

      // Allow updating URL if user entered a real URL; if keeping masked server URL, retain existing cfg.sourceUrl
      const effectiveUrl = (rawUrl && !rawUrl.includes("***") && !rawUrl.includes(".../edit"))
        ? rawUrl
        : cfg.sourceUrl;

      const parsed = parseAllowedSheetTarget(effectiveUrl, tabName);
      if (parsed.mode === "invalid") {
        return jsonSecurityResponse(
          { status: "error", message: "ลิงก์ไม่ถูกต้อง รองรับเฉพาะ Google Sheet หรือ Apps Script Web App (HTTPS)" },
          400
        );
      }

      // Modifying an already-set API token or replacing an existing connection when token-protected requires Admin if token is supplied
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
        hasApiToken: Boolean(cfg.appsScriptToken || Netlify.env.get("TMC_GSHEET_API_TOKEN"))
      });
    }

    if (action === "disconnectConnection") {
      cfg.sourceUrl = "";
      cfg.tabName = "";
      await saveSecurityConfig(cfg);
      return jsonSecurityResponse({ status: "ok" });
    }

    if (!WRITE_ACTIONS.has(action)) {
      return jsonSecurityResponse({ status: "error", message: "Unsupported action" }, 400);
    }

    // Strict server-side RBAC: only Admin sessions may mutate or delete spreadsheet rows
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
    const apiToken = cfg.appsScriptToken || Netlify.env.get("TMC_GSHEET_API_TOKEN") || "";

    const upstream = await fetch(target.execUrl, {
      method: "POST",
      redirect: "follow",
      headers: { "Content-Type": "text/plain;charset=utf-8" },
      body: JSON.stringify({
        action,
        sheetName,
        payload: sanitizedPayload,
        ...(apiToken ? { apiToken } : {})
      })
    });

    let upstreamResult: Record<string, unknown> = { status: "ok" };
    try {
      upstreamResult = (await upstream.json()) as Record<string, unknown>;
    } catch {
      // Apps Script occasionally redirects to HTML when misconfigured; treat non-2xx as error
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
    console.error("Sheets proxy error:", err);
    return jsonSecurityResponse({ status: "error", message: "Internal server error" }, 500);
  }
};
