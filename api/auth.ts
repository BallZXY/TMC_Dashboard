import { randomBytes } from "node:crypto";
import {
  buildSetCookie,
  checkRateLimit,
  clearFailedAttempts,
  generateBase32Secret,
  getClientIp,
  getCookieNames,
  getOrCreateSecurityConfig,
  getSigningSecret,
  hashSecretPbkdf2,
  jsonSecurityResponse,
  parseAllowedSheetTarget,
  readSession,
  readStep1,
  recordFailedAttempt,
  saveSecurityConfig,
  signToken,
  verifySecretPbkdf2,
  verifyTotpCode,
  type SessionClaims,
  type Step1Claims
} from "./_lib/security.js";

const SESSION_TTL_SEC = 8 * 3600;
const STEP1_TTL_SEC = 600;

function maskSheetUrl(rawUrl: string): string {
  if (!rawUrl) return "";
  const parsed = parseAllowedSheetTarget(rawUrl);
  if (parsed.mode === "apps_script") {
    return "https://script.google.com/macros/s/***/exec";
  }
  if (parsed.mode === "public_gviz") {
    return `https://docs.google.com/spreadsheets/d/${parsed.spreadsheetId.slice(0, 8)}.../edit`;
  }
  if (parsed.mode === "public_csv") {
    return `https://docs.google.com/spreadsheets/d/e/${parsed.pubId.slice(0, 8)}.../pub`;
  }
  return "";
}

export async function GET(req: Request): Promise<Response> {
  try {
    const cfg = await getOrCreateSecurityConfig();
    const session = readSession(req, cfg);
    const authenticated = Boolean(session?.auth);
    const isAdmin = Boolean(session?.auth && session?.admin);
    const target = parseAllowedSheetTarget(cfg.sourceUrl, cfg.tabName);
    const hasServerSheet = target.mode !== "invalid";

    return jsonSecurityResponse({
      ok: true,
      authenticated,
      isAdmin,
      totpEnabled: Boolean(cfg.totpEnabled && cfg.totpSecret),
      hasServerSheet,
      sheetMode: hasServerSheet ? target.mode : "none",
      maskedSource: authenticated && hasServerSheet ? maskSheetUrl(cfg.sourceUrl) : "",
      savedTabName: authenticated ? cfg.tabName : "",
      hasApiToken: authenticated ? Boolean(cfg.appsScriptToken || process.env.TMC_GSHEET_API_TOKEN) : false,
      sharedViewConfig: authenticated ? (cfg.sharedViewConfig || null) : null
    });
  } catch (err) {
    console.error("Auth GET error:", err);
    return jsonSecurityResponse({ ok: false, error: "Internal server error" }, 500);
  }
}

export async function POST(req: Request): Promise<Response> {
  try {
    const cfg = await getOrCreateSecurityConfig();
    const signingSecret = getSigningSecret(cfg);
    const { sessionName, step1Name } = getCookieNames(req);
    const clientKey = getClientIp(req);

    let body: Record<string, unknown> = {};
    try {
      body = (await req.json()) as Record<string, unknown>;
    } catch {
      return jsonSecurityResponse({ ok: false, error: "Invalid JSON body" }, 400);
    }

    const action = String(body.action || "");

    if (action === "step1") {
      const rl = checkRateLimit(`step1:${clientKey}`);
      if (!rl.allowed) {
        return jsonSecurityResponse(
          { ok: false, error: `กรอกผิดเกินกำหนด กรุณารอ ${rl.retryAfterSec} วินาทีแล้วลองใหม่อีกครั้ง`, retryAfterSec: rl.retryAfterSec },
          429
        );
      }

      const password = String(body.password ?? "");
      if (!verifySecretPbkdf2(password, cfg.passSalt, cfg.passHash)) {
        recordFailedAttempt(`step1:${clientKey}`);
        return jsonSecurityResponse({ ok: false, error: "รหัสผ่านไม่ถูกต้อง" }, 401);
      }

      clearFailedAttempts(`step1:${clientKey}`);
      const hasTotp = Boolean(cfg.totpEnabled && cfg.totpSecret);
      const enrollSecret = hasTotp ? undefined : generateBase32Secret(16);
      const step1Claims: Step1Claims = {
        stage: "step1",
        candidateSecret: enrollSecret,
        exp: Date.now() + STEP1_TTL_SEC * 1000
      };
      const step1Cookie = buildSetCookie(req, step1Name, signToken(step1Claims, signingSecret), STEP1_TTL_SEC);

      return jsonSecurityResponse(
        {
          ok: true,
          totpEnabled: hasTotp,
          ...(enrollSecret ? { enrollSecret } : {})
        },
        200,
        [step1Cookie]
      );
    }

    if (action === "step2_qr") {
      const step1 = readStep1(req, cfg);
      if (!step1 || step1.stage !== "step1") {
        return jsonSecurityResponse({ ok: false, code: "STEP1_EXPIRED", error: "เซสชันขั้นตอนที่ 1 หมดอายุ กรุณากรอกรหัสผ่านใหม่" }, 401);
      }

      // SECURITY: once 2FA is enrolled, knowing the password alone must never reveal
      // or replace the TOTP secret (that would turn 2FA into password-only login).
      if (cfg.totpEnabled && cfg.totpSecret) {
        return jsonSecurityResponse(
          {
            ok: false,
            code: "TOTP_LOCKED",
            error: "ผูก 2FA ไว้แล้ว — หากต้องการเพิ่ม/เปลี่ยนเครื่อง ให้เข้าสู่ระบบด้วยเครื่องเดิม แล้วไปที่ Admin → ตั้งค่า 2FA"
          },
          403
        );
      }

      const candidateSecret = generateBase32Secret(16);
      const updatedStep1: Step1Claims = {
        stage: "step1",
        candidateSecret,
        exp: Date.now() + STEP1_TTL_SEC * 1000
      };
      const step1Cookie = buildSetCookie(req, step1Name, signToken(updatedStep1, signingSecret), STEP1_TTL_SEC);
      return jsonSecurityResponse({ ok: true, secret: candidateSecret, rotating: true }, 200, [step1Cookie]);
    }

    if (action === "step2_verify") {
      const rl = checkRateLimit(`step2:${clientKey}`);
      if (!rl.allowed) {
        return jsonSecurityResponse(
          { ok: false, error: `กรอกผิดเกินกำหนด กรุณารอ ${rl.retryAfterSec} วินาทีแล้วลองใหม่อีกครั้ง`, retryAfterSec: rl.retryAfterSec },
          429
        );
      }

      const step1 = readStep1(req, cfg);
      if (!step1 || step1.stage !== "step1") {
        return jsonSecurityResponse({ ok: false, error: "เซสชันขั้นตอนที่ 1 หมดอายุ กรุณากรอกรหัสผ่านใหม่" }, 401);
      }

      const otp = String(body.otp ?? "").trim();
      const isEnrolled = Boolean(cfg.totpEnabled && cfg.totpSecret);
      // Enrollment candidates from the step1 cookie are only honoured while no 2FA exists yet
      const enrollCandidate = isEnrolled ? "" : (step1.candidateSecret || "");
      const targetSecret = isEnrolled ? cfg.totpSecret : enrollCandidate;
      if (!targetSecret || !verifyTotpCode(targetSecret, otp, 1)) {
        recordFailedAttempt(`step2:${clientKey}`);
        return jsonSecurityResponse(
          { ok: false, error: "รหัส OTP 6 หลักไม่ถูกต้องหรือหมดอายุ กรุณาดูรหัสล่าสุดบนมือถือ" },
          401
        );
      }

      clearFailedAttempts(`step2:${clientKey}`);
      if (!isEnrolled && enrollCandidate) {
        cfg.totpSecret = enrollCandidate;
        cfg.totpEnabled = true;
        await saveSecurityConfig(cfg);
      }

      const sessionClaims: SessionClaims = {
        auth: true,
        admin: false,
        exp: Date.now() + SESSION_TTL_SEC * 1000
      };
      const sessionCookie = buildSetCookie(req, sessionName, signToken(sessionClaims, signingSecret), SESSION_TTL_SEC);
      const clearStep1 = buildSetCookie(req, step1Name, "", 0);
      const sheetTarget = parseAllowedSheetTarget(cfg.sourceUrl, cfg.tabName);
      const hasServerSheet = sheetTarget.mode !== "invalid";

      return jsonSecurityResponse(
        {
          ok: true,
          authenticated: true,
          isAdmin: false,
          totpEnabled: true,
          hasServerSheet,
          sheetMode: hasServerSheet ? sheetTarget.mode : "none",
          maskedSource: hasServerSheet ? maskSheetUrl(cfg.sourceUrl) : "",
          savedTabName: cfg.tabName,
          hasApiToken: Boolean(cfg.appsScriptToken || process.env.TMC_GSHEET_API_TOKEN),
          sharedViewConfig: cfg.sharedViewConfig || null
        },
        200,
        [sessionCookie, clearStep1]
      );
    }

    if (action === "logout") {
      return jsonSecurityResponse(
        { ok: true },
        200,
        [buildSetCookie(req, sessionName, "", 0), buildSetCookie(req, step1Name, "", 0)]
      );
    }

    const session = readSession(req, cfg);
    if (!session || !session.auth) {
      return jsonSecurityResponse({ ok: false, error: "กรุณาเข้าสู่ระบบก่อนดำเนินการ" }, 401);
    }

    if (action === "unlock_admin") {
      const rl = checkRateLimit(`admin:${clientKey}`);
      if (!rl.allowed) {
        return jsonSecurityResponse(
          { ok: false, error: `กรอกรหัสผิดเกินกำหนด กรุณารอ ${rl.retryAfterSec} วินาที` },
          429
        );
      }

      const pin = String(body.pin ?? "").trim();
      if (!verifySecretPbkdf2(pin, cfg.adminSalt, cfg.adminHash)) {
        recordFailedAttempt(`admin:${clientKey}`);
        return jsonSecurityResponse({ ok: false, error: "รหัสผ่าน Admin ไม่ถูกต้อง" }, 401);
      }

      clearFailedAttempts(`admin:${clientKey}`);
      const upgraded: SessionClaims = {
        auth: true,
        admin: true,
        exp: Date.now() + SESSION_TTL_SEC * 1000
      };
      return jsonSecurityResponse(
        { ok: true, isAdmin: true },
        200,
        [buildSetCookie(req, sessionName, signToken(upgraded, signingSecret), SESSION_TTL_SEC)]
      );
    }

    if (action === "logout_admin") {
      const downgraded: SessionClaims = {
        auth: true,
        admin: false,
        exp: Date.now() + SESSION_TTL_SEC * 1000
      };
      return jsonSecurityResponse(
        { ok: true, isAdmin: false },
        200,
        [buildSetCookie(req, sessionName, signToken(downgraded, signingSecret), SESSION_TTL_SEC)]
      );
    }

    if (!session.admin) {
      return jsonSecurityResponse({ ok: false, error: "เฉพาะผู้ดูแลระบบ (Admin Mode) เท่านั้นที่ดำเนินการได้" }, 403);
    }

    if (action === "change_password") {
      const currentPassword = String(body.currentPassword ?? "");
      const newPassword = String(body.newPassword ?? "").trim();
      if (!verifySecretPbkdf2(currentPassword, cfg.passSalt, cfg.passHash)) {
        return jsonSecurityResponse({ ok: false, error: "รหัสผ่านปัจจุบันไม่ถูกต้อง" }, 401);
      }
      if (newPassword.length < 8) {
        return jsonSecurityResponse({ ok: false, error: "รหัสผ่านใหม่ต้องมีอย่างน้อย 8 ตัวอักษร" }, 400);
      }
      cfg.passSalt = randomBytes(16).toString("hex");
      cfg.passHash = hashSecretPbkdf2(newPassword, cfg.passSalt);
      // Rotate signing secret so every other existing session is logged out
      cfg.signingSecret = randomBytes(32).toString("hex");
      await saveSecurityConfig(cfg);
      const freshSession: SessionClaims = { auth: true, admin: true, exp: Date.now() + SESSION_TTL_SEC * 1000 };
      return jsonSecurityResponse(
        { ok: true },
        200,
        [buildSetCookie(req, sessionName, signToken(freshSession, getSigningSecret(cfg)), SESSION_TTL_SEC)]
      );
    }

    if (action === "change_admin_pin") {
      const newPin = String(body.newPin ?? "").trim();
      if (newPin.length < 4) {
        return jsonSecurityResponse({ ok: false, error: "กรุณากรอกรหัสผ่านใหม่อย่างน้อย 4 ตัวอักษร" }, 400);
      }
      cfg.adminSalt = randomBytes(16).toString("hex");
      cfg.adminHash = hashSecretPbkdf2(newPin, cfg.adminSalt);
      await saveSecurityConfig(cfg);
      return jsonSecurityResponse({ ok: true });
    }

    if (action === "admin_totp_prepare") {
      const regenerate = Boolean(body.regenerate);
      const candidate = (!regenerate && cfg.totpEnabled && cfg.totpSecret)
        ? cfg.totpSecret
        : generateBase32Secret(20);
      const updatedSession: SessionClaims = {
        auth: true,
        admin: true,
        adminTotpCandidate: candidate,
        exp: session.exp
      };
      return jsonSecurityResponse(
        { ok: true, secret: candidate },
        200,
        [buildSetCookie(req, sessionName, signToken(updatedSession, signingSecret), SESSION_TTL_SEC)]
      );
    }

    if (action === "admin_totp_enable") {
      const otp = String(body.otp ?? "").trim();
      const candidate = session.adminTotpCandidate || cfg.totpSecret;
      if (!candidate || !verifyTotpCode(candidate, otp, 1)) {
        return jsonSecurityResponse(
          { ok: false, error: "รหัส OTP 6 หลักไม่ตรงกับ QR Code นี้ กรุณาสแกนและกรอกรหัสล่าสุดอีกครั้ง" },
          400
        );
      }
      cfg.totpSecret = candidate;
      cfg.totpEnabled = true;
      await saveSecurityConfig(cfg);

      const cleanedSession: SessionClaims = {
        auth: true,
        admin: true,
        exp: session.exp
      };
      return jsonSecurityResponse(
        { ok: true, totpEnabled: true },
        200,
        [buildSetCookie(req, sessionName, signToken(cleanedSession, signingSecret), SESSION_TTL_SEC)]
      );
    }

    if (action === "admin_totp_disable") {
      cfg.totpEnabled = false;
      cfg.totpSecret = "";
      await saveSecurityConfig(cfg);
      return jsonSecurityResponse({ ok: true, totpEnabled: false });
    }

    return jsonSecurityResponse({ ok: false, error: "Unsupported action" }, 400);
  } catch (err) {
    console.error("Auth POST error:", err);
    return jsonSecurityResponse({ ok: false, error: "Internal server error" }, 500);
  }
}
