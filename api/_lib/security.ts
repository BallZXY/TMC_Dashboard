import { createHmac, pbkdf2Sync, randomBytes, timingSafeEqual } from "node:crypto";
import { get, put } from "@vercel/blob";

export interface SharedViewConfig {
  activeTab?: string;
  selectedGroupCol?: string;
  customCardConfigs?: Array<{ col: string; val: string }> | null;
  urgentRuleConfig?: { col: string; val: string };
  visibleTableHeaders?: string[];
  rowCutoffLimit?: number;
  rowCutoffBaselineFilled?: number;
  hideTemplateBlanks?: boolean;
  updatedAt?: string;
}

export interface SecurityConfig {
  signingSecret: string;
  passSalt: string;
  passHash: string;
  adminSalt: string;
  adminHash: string;
  seedPassDigest?: string;
  seedAdminDigest?: string;
  totpEnabled: boolean;
  totpSecret: string;
  sourceUrl: string;
  tabName: string;
  appsScriptToken: string;
  sharedViewConfig?: SharedViewConfig;
  updatedAt: string;
}

export interface SessionClaims {
  auth: boolean;
  admin: boolean;
  adminTotpCandidate?: string;
  exp: number;
}

export interface Step1Claims {
  stage: "step1";
  candidateSecret?: string;
  exp: number;
}

const BASE32_ALPHABET = "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567";
const BLOB_CONFIG_PATH = "tmc-security-v1/config.json";

const FUNCTION_SECURITY_HEADERS: Record<string, string> = {
  "Content-Type": "application/json; charset=utf-8",
  "Cache-Control": "no-store, no-cache, must-revalidate",
  "Pragma": "no-cache",
  "Expires": "0",
  "X-Content-Type-Options": "nosniff",
  "X-Frame-Options": "DENY",
  "Referrer-Policy": "strict-origin-when-cross-origin",
  "Cross-Origin-Opener-Policy": "same-origin",
  "Cross-Origin-Resource-Policy": "same-origin",
  "Content-Security-Policy": "default-src 'none'; frame-ancestors 'none'"
};

// Warm-instance sliding-window brute-force guard
const attemptBuckets = new Map<string, { count: number; lockedUntil: number }>();
let memoryFallbackConfig: SecurityConfig | null = null;

export function getClientIp(req: Request): string {
  // Vercel sets x-real-ip / x-vercel-forwarded-for itself; prefer them over client-spoofable values
  const realIp = req.headers.get("x-real-ip")?.trim();
  if (realIp) return realIp;
  const vercelFwd = req.headers.get("x-vercel-forwarded-for")?.split(",")[0]?.trim();
  if (vercelFwd) return vercelFwd;
  const xff = req.headers.get("x-forwarded-for")?.split(",")[0]?.trim();
  return xff || "local";
}

export async function fetchWithTimeout(url: string, init: RequestInit = {}, timeoutMs = 30000): Promise<Response> {
  const controller = new AbortController();
  const timer = setTimeout(() => controller.abort(), timeoutMs);
  try {
    return await fetch(url, { ...init, signal: controller.signal });
  } finally {
    clearTimeout(timer);
  }
}

export function checkRateLimit(clientKey: string): { allowed: boolean; retryAfterSec: number } {
  const now = Date.now();
  const entry = attemptBuckets.get(clientKey);
  if (entry && now < entry.lockedUntil) {
    return { allowed: false, retryAfterSec: Math.max(1, Math.ceil((entry.lockedUntil - now) / 1000)) };
  }
  return { allowed: true, retryAfterSec: 0 };
}

export function recordFailedAttempt(clientKey: string): void {
  const now = Date.now();
  const cur = attemptBuckets.get(clientKey) || { count: 0, lockedUntil: 0 };
  cur.count += 1;
  if (cur.count >= 5) {
    cur.lockedUntil = now + 30_000;
    cur.count = 0;
  }
  attemptBuckets.set(clientKey, cur);
}

export function clearFailedAttempts(clientKey: string): void {
  attemptBuckets.delete(clientKey);
}

export function jsonSecurityResponse(
  body: Record<string, unknown>,
  status = 200,
  setCookies: string[] = []
): Response {
  const headers = new Headers(FUNCTION_SECURITY_HEADERS);
  for (const cookie of setCookies) {
    headers.append("Set-Cookie", cookie);
  }
  return new Response(JSON.stringify(body), { status, headers });
}

export function hashSecretPbkdf2(plain: string, saltHex: string): string {
  return pbkdf2Sync(String(plain ?? ""), saltHex, 100_000, 32, "sha256").toString("hex");
}

export function verifySecretPbkdf2(plain: string, saltHex: string, expectedHex: string): boolean {
  if (!saltHex || !expectedHex) return false;
  const computed = Buffer.from(hashSecretPbkdf2(plain, saltHex), "hex");
  const expected = Buffer.from(expectedHex, "hex");
  if (computed.length !== expected.length) return false;
  return timingSafeEqual(computed, expected);
}

export function generateBase32Secret(length = 20): string {
  const bytes = randomBytes(length);
  let out = "";
  for (let i = 0; i < length; i++) {
    out += BASE32_ALPHABET[bytes[i] % 32];
  }
  return out;
}

function base32ToBuffer(base32: string): Buffer {
  const clean = String(base32 || "").toUpperCase().replace(/[^A-Z2-7]/g, "");
  let bits = 0;
  let value = 0;
  const out: number[] = [];
  for (let i = 0; i < clean.length; i++) {
    const idx = BASE32_ALPHABET.indexOf(clean[i]);
    if (idx === -1) continue;
    value = (value << 5) | idx;
    bits += 5;
    if (bits >= 8) {
      out.push((value >>> (bits - 8)) & 0xff);
      bits -= 8;
    }
  }
  return Buffer.from(out);
}

export function generateTotpCode(secretBase32: string, epochSeconds = Math.floor(Date.now() / 1000)): string {
  const counter = Math.floor(epochSeconds / 30);
  const counterBuf = Buffer.alloc(8);
  counterBuf.writeUInt32BE(Math.floor(counter / 0x100000000), 0);
  counterBuf.writeUInt32BE(counter >>> 0, 4);

  const keyBuf = base32ToBuffer(secretBase32);
  const hmac = createHmac("sha1", keyBuf).update(counterBuf).digest();
  const offset = hmac[hmac.length - 1] & 0x0f;
  const binary =
    ((hmac[offset] & 0x7f) << 24) |
    ((hmac[offset + 1] & 0xff) << 16) |
    ((hmac[offset + 2] & 0xff) << 8) |
    (hmac[offset + 3] & 0xff);

  return String(binary % 1_000_000).padStart(6, "0");
}

export function verifyTotpCode(secretBase32: string, inputOtp: string, windowSteps = 1): boolean {
  const cleanOtp = String(inputOtp || "").replace(/\D/g, "");
  if (!secretBase32 || cleanOtp.length !== 6) return false;
  const nowSec = Math.floor(Date.now() / 1000);
  const inputBuf = Buffer.from(cleanOtp, "utf8");
  let matched = false;
  for (let step = -windowSteps; step <= windowSteps; step++) {
    const expectedBuf = Buffer.from(generateTotpCode(secretBase32, nowSec + step * 30), "utf8");
    if (expectedBuf.length === inputBuf.length && timingSafeEqual(expectedBuf, inputBuf)) {
      matched = true;
    }
  }
  return matched;
}

export function signToken(payload: object, secret: string): string {
  const dataB64 = Buffer.from(JSON.stringify(payload), "utf8").toString("base64url");
  const sigB64 = createHmac("sha256", secret).update(dataB64).digest("base64url");
  return `${dataB64}.${sigB64}`;
}

export function verifyToken<T extends { exp?: number }>(rawToken: string | undefined, secret: string): T | null {
  if (!rawToken || !secret) return null;
  const dotIdx = rawToken.indexOf(".");
  if (dotIdx <= 0) return null;
  const dataB64 = rawToken.slice(0, dotIdx);
  const sigB64 = rawToken.slice(dotIdx + 1);
  const expectedSig = createHmac("sha256", secret).update(dataB64).digest("base64url");
  const a = Buffer.from(sigB64, "utf8");
  const b = Buffer.from(expectedSig, "utf8");
  if (a.length !== b.length || !timingSafeEqual(a, b)) return null;
  try {
    const parsed = JSON.parse(Buffer.from(dataB64, "base64url").toString("utf8")) as T;
    if (typeof parsed.exp !== "number" || Date.now() >= parsed.exp) return null;
    return parsed;
  } catch {
    return null;
  }
}

export function parseCookies(req: Request): Record<string, string> {
  const header = req.headers.get("cookie") || "";
  const out: Record<string, string> = {};
  for (const part of header.split(";")) {
    const eqIdx = part.indexOf("=");
    if (eqIdx <= 0) continue;
    const key = part.slice(0, eqIdx).trim();
    const val = part.slice(eqIdx + 1).trim();
    if (key) {
      try {
        out[key] = decodeURIComponent(val);
      } catch {
        out[key] = val;
      }
    }
  }
  return out;
}

export function getCookieNames(req: Request): { sessionName: string; step1Name: string; isSecure: boolean } {
  const proto = req.headers.get("x-forwarded-proto") || "";
  const isSecure = req.url.startsWith("https://") || proto.split(",")[0]?.trim() === "https";
  return {
    sessionName: isSecure ? "__Host-tmc_session" : "tmc_session",
    step1Name: isSecure ? "__Host-tmc_step1" : "tmc_step1",
    isSecure
  };
}

export function buildSetCookie(req: Request, name: string, value: string, maxAgeSeconds: number): string {
  const { isSecure } = getCookieNames(req);
  const attrs = [
    `${name}=${encodeURIComponent(value)}`,
    "Path=/",
    "HttpOnly",
    "SameSite=Strict",
    `Max-Age=${Math.max(0, Math.floor(maxAgeSeconds))}`
  ];
  if (isSecure) attrs.push("Secure");
  return attrs.join("; ");
}

function computeSeedDigest(role: string, secret: string): string {
  return createHmac("sha256", "tmc-seed-digest-v1").update(`${role}:${secret}`).digest("hex");
}

function hasVercelBlobCredentials(): boolean {
  return Boolean(process.env.BLOB_READ_WRITE_TOKEN || process.env.BLOB_STORE_ID);
}

async function readBlobConfig(): Promise<SecurityConfig | null> {
  if (!hasVercelBlobCredentials()) {
    return memoryFallbackConfig;
  }
  // IMPORTANT: a transient read error must NOT be treated as "no config",
  // otherwise a fresh config would overwrite the saved 2FA secret / sheet URL.
  const result = await get(BLOB_CONFIG_PATH, { access: "private", useCache: false });
  if (!result) {
    return null; // genuinely not created yet
  }
  if (result.statusCode !== 200 || !result.stream) {
    throw new Error(`Unexpected Blob read status ${result.statusCode}`);
  }
  const raw = await new Response(result.stream).text();
  if (!raw) throw new Error("Empty security config blob");
  return JSON.parse(raw) as SecurityConfig;
}

async function writeBlobConfig(cfg: SecurityConfig): Promise<void> {
  if (!hasVercelBlobCredentials()) {
    memoryFallbackConfig = cfg;
    return;
  }
  // Let errors propagate so the API reports failure instead of pretending the change was saved
  await put(BLOB_CONFIG_PATH, JSON.stringify(cfg), {
    access: "private",
    addRandomSuffix: false,
    allowOverwrite: true,
    contentType: "application/json"
  });
  memoryFallbackConfig = cfg;
}

export async function getOrCreateSecurityConfig(): Promise<SecurityConfig> {
  const initPass = process.env.TMC_INITIAL_PASSWORD || "TMC2026!";
  const initPin = process.env.TMC_INITIAL_ADMIN_PIN || "TMC2026!";
  const currentPassDigest = computeSeedDigest("pass", initPass);
  const currentAdminDigest = computeSeedDigest("admin", initPin);

  const existing = await readBlobConfig();
  if (existing && existing.passHash && existing.adminHash) {
    let updated = false;

    if (existing.seedPassDigest !== currentPassDigest) {
      if (existing.seedPassDigest || initPass !== "1234") {
        existing.passSalt = randomBytes(16).toString("hex");
        existing.passHash = hashSecretPbkdf2(initPass, existing.passSalt);
        existing.signingSecret = randomBytes(32).toString("hex");
      }
      existing.seedPassDigest = currentPassDigest;
      updated = true;
    }

    if (existing.seedAdminDigest !== currentAdminDigest) {
      if (existing.seedAdminDigest || initPin !== "1234") {
        existing.adminSalt = randomBytes(16).toString("hex");
        existing.adminHash = hashSecretPbkdf2(initPin, existing.adminSalt);
      }
      existing.seedAdminDigest = currentAdminDigest;
      updated = true;
    }

    if (updated) {
      existing.updatedAt = new Date().toISOString();
      await writeBlobConfig(existing);
    }
    return existing;
  }

  const deterministicFallbackSecret = createHmac("sha256", "tmc-vercel-fallback-v1")
    .update(`${initPass}:${initPin}`)
    .digest("hex");

  const passSalt = hasVercelBlobCredentials()
    ? randomBytes(16).toString("hex")
    : deterministicFallbackSecret.slice(0, 32);
  const adminSalt = hasVercelBlobCredentials()
    ? randomBytes(16).toString("hex")
    : deterministicFallbackSecret.slice(32, 64);

  const created: SecurityConfig = {
    signingSecret: hasVercelBlobCredentials()
      ? randomBytes(32).toString("hex")
      : deterministicFallbackSecret,
    passSalt,
    passHash: hashSecretPbkdf2(initPass, passSalt),
    adminSalt,
    adminHash: hashSecretPbkdf2(initPin, adminSalt),
    seedPassDigest: currentPassDigest,
    seedAdminDigest: currentAdminDigest,
    totpEnabled: false,
    totpSecret: "",
    sourceUrl: process.env.TMC_GSHEET_SOURCE_URL || "",
    tabName: "",
    appsScriptToken: process.env.TMC_GSHEET_API_TOKEN || "",
    sharedViewConfig: {
      activeTab: "",
      selectedGroupCol: "",
      customCardConfigs: null,
      urgentRuleConfig: { col: "__AUTO__", val: "__AUTO__" },
      visibleTableHeaders: [],
      rowCutoffLimit: 0,
      rowCutoffBaselineFilled: 0,
      hideTemplateBlanks: true,
      updatedAt: ""
    },
    updatedAt: new Date().toISOString()
  };

  await writeBlobConfig(created);
  return created;
}

export async function saveSecurityConfig(cfg: SecurityConfig): Promise<void> {
  cfg.updatedAt = new Date().toISOString();
  await writeBlobConfig(cfg);
}

export function getSigningSecret(cfg: SecurityConfig): string {
  return process.env.TMC_SESSION_SECRET || cfg.signingSecret;
}

export function readSession(req: Request, cfg: SecurityConfig): SessionClaims | null {
  const cookies = parseCookies(req);
  const { sessionName } = getCookieNames(req);
  return verifyToken<SessionClaims>(cookies[sessionName], getSigningSecret(cfg));
}

export function readStep1(req: Request, cfg: SecurityConfig): Step1Claims | null {
  const cookies = parseCookies(req);
  const { step1Name } = getCookieNames(req);
  return verifyToken<Step1Claims>(cookies[step1Name], getSigningSecret(cfg));
}

export type ParsedSheetTarget =
  | { mode: "apps_script"; execUrl: string; tabName: string }
  | { mode: "public_gviz"; spreadsheetId: string; gid: string; tabName: string }
  | { mode: "public_csv"; pubId: string; gid: string; tabName: string }
  | { mode: "invalid" };

export function parseAllowedSheetTarget(rawInput: string, tabOverride = ""): ParsedSheetTarget {
  const trimmed = String(rawInput || "").trim();
  if (!trimmed) return { mode: "invalid" };

  let parsedUrl: URL;
  try {
    parsedUrl = new URL(trimmed);
  } catch {
    return { mode: "invalid" };
  }

  if (parsedUrl.protocol !== "https:") {
    return { mode: "invalid" };
  }

  // Strict allowlist against SSRF (OWASP A10)
  if (parsedUrl.hostname === "script.google.com" && parsedUrl.pathname.startsWith("/macros/")) {
    return {
      mode: "apps_script",
      execUrl: parsedUrl.toString(),
      tabName: String(tabOverride || "").trim().slice(0, 120)
    };
  }

  if (parsedUrl.hostname === "docs.google.com") {
    const pubMatch = parsedUrl.pathname.match(/^\/spreadsheets\/d\/e\/([a-zA-Z0-9-_]+)/);
    if (pubMatch) {
      const gidMatch = trimmed.match(/[#&?]gid=([0-9]+)/);
      return {
        mode: "public_csv",
        pubId: pubMatch[1],
        gid: gidMatch ? gidMatch[1] : "",
        tabName: String(tabOverride || "").trim().slice(0, 120)
      };
    }

    const match = parsedUrl.pathname.match(/^\/spreadsheets\/d\/([a-zA-Z0-9-_]+)/);
    if (match && match[1] !== "e") {
      const gidMatch = trimmed.match(/[#&?]gid=([0-9]+)/);
      return {
        mode: "public_gviz",
        spreadsheetId: match[1],
        gid: gidMatch ? gidMatch[1] : "",
        tabName: String(tabOverride || "").trim().slice(0, 120)
      };
    }
  }

  return { mode: "invalid" };
}

export function sanitizeSpreadsheetValue(val: unknown): string {
  if (val === undefined || val === null) return "";
  const str = String(val);
  if (!str) return "";
  if (/^\d{4}-\d{2}-\d{2}$/.test(str)) return "'" + str;
  const trimmed = str.trim();
  if (/^[-+]?\d+(\.\d+)?%?$/.test(trimmed)) return str;
  if (/^[\t\r\n]/.test(str) || /^[=+\-@]/.test(trimmed)) {
    return "'" + str;
  }
  return str;
}
