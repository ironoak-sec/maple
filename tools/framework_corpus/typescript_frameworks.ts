// Multi-framework TypeScript security API corpus: Express, NestJS, Fastify, Hono,
// DOMPurify, sanitize-html, validator, escape-html, xss, shell-quote, Prisma, TypeORM, Sequelize, pg, js-yaml.

import * as fs from "fs";
import * as path from "path";
import * as child_process from "child_process";
import DOMPurify from "dompurify";
import sanitizeHtml from "sanitize-html";
import validator from "validator";
import escapeHtml from "escape-html";
import xss from "xss";
import { quote } from "shell-quote";
import * as yaml from "js-yaml";
import axios from "axios";

interface HttpRequest {
  query: Record<string, string>;
  params: Record<string, string>;
  body: Record<string, string>;
  header(name: string): string;
}

interface HttpResponse {
  send(body: string): void;
  redirect(url: string): void;
  setHeader(name: string, value: string): void;
  json(data: unknown): void;
}

export async function expressAndSanitizers(
  req: HttpRequest,
  res: HttpResponse,
  pgPool: any,
  prisma: any,
  sequelize: any,
  typeormRepo: any,
  ldapClient: any,
  xpathEngine: any,
  xmlParser: any,
  metrics: any,
) {
  // Sources
  const rawHdr = req.header("X-Client-Id"); // MAPLE_LABEL: SOURCE_HTTP
  const envUrl = process.env.get("API_ENDPOINT"); // MAPLE_LABEL: SOURCE_ENV_FILE
  const cfgText = fs.readFileSync("config.ini", "utf8"); // MAPLE_LABEL: SOURCE_ENV_FILE

  // Propagators
  const trimmed = rawHdr.trim(); // MAPLE_LABEL: PROPAGATOR
  const lowered = trimmed.toLowerCase(); // MAPLE_LABEL: PROPAGATOR
  const sliced = lowered.slice(0, 64); // MAPLE_LABEL: PROPAGATOR
  const replaced = sliced.replace("-", "_"); // MAPLE_LABEL: PROPAGATOR

  // HTML sanitizers
  const safeDom = DOMPurify.sanitize(rawHdr); // MAPLE_LABEL: SAN_HTML
  const safeSan = sanitizeHtml(rawHdr); // MAPLE_LABEL: SAN_HTML
  const safeValEsc = validator.escape(rawHdr); // MAPLE_LABEL: SAN_HTML
  const safeEscHtml = escapeHtml(rawHdr); // MAPLE_LABEL: SAN_HTML
  const safeXss = xss(rawHdr); // MAPLE_LABEL: SAN_HTML

  // SQL / Shell / Path / URL / Strict sanitizers
  const safePgLit = pgPool.escapeLiteral(replaced); // MAPLE_LABEL: SAN_SQL
  const safePgIdent = pgPool.escapeIdentifier(replaced); // MAPLE_LABEL: SAN_SQL
  const safeShell = quote(["ls", replaced]); // MAPLE_LABEL: SAN_SHELL
  const safeBase = path.basename(replaced); // MAPLE_LABEL: SAN_PATH
  const safeUrl = encodeURIComponent(replaced); // MAPLE_LABEL: SAN_URL
  const safeInt = parseInt(replaced, 10); // MAPLE_LABEL: SAN_STRICT
  const safeNum = Number(replaced); // MAPLE_LABEL: SAN_STRICT

  // Guard predicates
  if (validator.isUUID(replaced)) { // MAPLE_LABEL: GUARD_PRED
    metrics.record("valid_uuid"); // MAPLE_LABEL: NONE
  }
  if (validator.isURL(envUrl)) { // MAPLE_LABEL: GUARD_PRED
    metrics.record("valid_url"); // MAPLE_LABEL: NONE
  }
  if (validator.isAlphanumeric(replaced)) { // MAPLE_LABEL: GUARD_PRED
    metrics.record("valid_alnum"); // MAPLE_LABEL: NONE
  }
  if (validator.isInt(replaced)) { // MAPLE_LABEL: GUARD_PRED
    metrics.record("valid_int"); // MAPLE_LABEL: NONE
  }

  // Safe deserialization & XML
  const parsedJson = JSON.parse(cfgText); // MAPLE_LABEL: SAFE_DESER_XML
  const safeYaml = yaml.load(cfgText, { schema: yaml.JSON_SCHEMA }); // MAPLE_LABEL: SAFE_DESER_XML

  // Sinks
  const sqlQuery = "SELECT * FROM orders WHERE code = '" + replaced + "'";
  await pgPool.query(sqlQuery); // MAPLE_LABEL: SINK_SQLI
  await prisma.$queryRawUnsafe(sqlQuery); // MAPLE_LABEL: SINK_SQLI
  await sequelize.query(sqlQuery); // MAPLE_LABEL: SINK_SQLI
  await typeormRepo.query(sqlQuery); // MAPLE_LABEL: SINK_SQLI

  const bashCmd = "sh -c grep " + replaced;
  child_process.exec(bashCmd); // MAPLE_LABEL: SINK_CMDI
  child_process.execSync(bashCmd); // MAPLE_LABEL: SINK_CMDI

  const htmlChunk = "<div>Hello " + rawHdr + "</div>";
  res.send(htmlChunk); // MAPLE_LABEL: SINK_XSS
  document.write(htmlChunk); // MAPLE_LABEL: SINK_XSS

  fs.readFile(replaced, "utf8", () => {}); // MAPLE_LABEL: SINK_PATH
  fs.unlinkSync(replaced); // MAPLE_LABEL: SINK_PATH

  const targetUrl = "https://internal.local/" + replaced;
  await fetch(targetUrl); // MAPLE_LABEL: SINK_SSRF
  await axios.get(targetUrl); // MAPLE_LABEL: SINK_SSRF

  const unsafeYaml = yaml.load(rawHdr); // MAPLE_LABEL: SINK_DESER
  const xmlDoc = xmlParser.parseXml(rawHdr); // MAPLE_LABEL: SINK_XXE
  ldapClient.search("dc=corp,dc=local", { filter: "(cn=" + replaced + ")" }); // MAPLE_LABEL: SINK_LDAPI
  xpathEngine.select("//account[@id='" + replaced + "']", xmlDoc); // MAPLE_LABEL: SINK_XPATHI
  const evaluated = eval(rawHdr); // MAPLE_LABEL: SINK_CODEI
  res.redirect(targetUrl); // MAPLE_LABEL: SINK_REDIRECT
  res.setHeader("X-Custom-User", rawHdr); // MAPLE_LABEL: SINK_HEADER_LOG

  // Benign application calls (NONE)
  const items = ["alpha", "beta", "gamma"];
  items.push("delta"); // MAPLE_LABEL: NONE
  const total = Math.max(items.length, safeInt, safeNum); // MAPLE_LABEL: NONE
  const payload = JSON.stringify({ total, safeDom, safeSan, safeValEsc, safeEscHtml, safeXss }); // MAPLE_LABEL: NONE
  const now = Date.now(); // MAPLE_LABEL: NONE
  console.debug("processed batch", now); // MAPLE_LABEL: NONE
  res.json({ ok: true, safePgLit, safePgIdent, safeShell, safeBase, safeUrl, parsedJson, safeYaml, unsafeYaml, evaluated, payload }); // MAPLE_LABEL: NONE
}

export function fastifyAndHonoHelpers(honoCtx: any, fastifyReq: any, fastifyReply: any, honoHtml: any) {
  const queryId = honoCtx.req.query("id"); // MAPLE_LABEL: SOURCE_HTTP
  const fastifyHeader = fastifyReq.headers.get("x-token"); // MAPLE_LABEL: SOURCE_HTTP
  const safeHono = honoHtml.escapeHtml(queryId); // MAPLE_LABEL: SAN_HTML
  const upperTok = fastifyHeader.toUpperCase(); // MAPLE_LABEL: PROPAGATOR
  fastifyReply.header("X-Audit", upperTok); // MAPLE_LABEL: SINK_HEADER_LOG
  const tagList = [safeHono, upperTok];
  const joinedTags = tagList.join("-"); // MAPLE_LABEL: PROPAGATOR
  const len = Math.min(joinedTags.length, 100); // MAPLE_LABEL: NONE
  return { safeHono, len };
}
