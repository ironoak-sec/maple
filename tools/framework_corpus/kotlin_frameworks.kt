// Multi-framework Kotlin security API corpus: Ktor, Spring Boot Kotlin, Exposed, Android,
// Jsoup, Java Encoder, Commons IO, javax.xml, javax.naming.

package com.example.corpus

import java.io.File
import java.io.ObjectInputStream
import java.net.HttpURLConnection
import java.net.URL
import java.sql.Connection
import java.util.UUID
import javax.naming.directory.DirContext
import javax.script.ScriptEngine
import javax.xml.parsers.DocumentBuilder
import javax.xml.xpath.XPath

fun handleKtorSpringAndroid(
    call: ApplicationCall,
    servletReq: HttpServletRequest,
    servletResp: HttpServletResponse,
    sqlConn: Connection,
    exposedTx: Transaction,
    dirCtx: DirContext,
    xpath: XPath,
    docBuilder: DocumentBuilder,
    scriptEngine: ScriptEngine,
    ois: ObjectInputStream,
    objectMapper: ObjectMapper,
    metrics: MetricsCollector
) {
    // Sources
    val rawQuery = servletReq.getParameter("q") // MAPLE_LABEL: SOURCE_HTTP
    val rawHeader = servletReq.getHeader("X-Client") // MAPLE_LABEL: SOURCE_HTTP
    val ktorParam = call.parameters.get("id") // MAPLE_LABEL: SOURCE_HTTP
    val envHost = System.getenv("API_HOST") // MAPLE_LABEL: SOURCE_ENV_FILE
    val sysProp = System.getProperty("data.root") // MAPLE_LABEL: SOURCE_ENV_FILE

    // Propagators
    val trimmed = rawQuery.trim() // MAPLE_LABEL: PROPAGATOR
    val lowered = trimmed.lowercase() // MAPLE_LABEL: PROPAGATOR
    val replaced = lowered.replace(" ", "_") // MAPLE_LABEL: PROPAGATOR
    val combined = replaced.plus("_kt") // MAPLE_LABEL: PROPAGATOR

    // HTML Sanitizers (Android, Jsoup, Java Encoder)
    val safeAndroidText = TextUtils.htmlEncode(rawQuery) // MAPLE_LABEL: SAN_HTML
    val safeAndroidHtml = Html.escapeHtml(rawQuery) // MAPLE_LABEL: SAN_HTML
    val safelist = Safelist.basic() // MAPLE_LABEL: NONE
    val safeJsoup = Jsoup.clean(rawQuery, safelist) // MAPLE_LABEL: SAN_HTML
    val safeEncode = Encode.forHtml(rawQuery) // MAPLE_LABEL: SAN_HTML
    val safeEncodeAttr = Encode.forHtmlAttribute(rawQuery) // MAPLE_LABEL: SAN_HTML

    // SQL / URL / Path / Shell / Strict sanitizers
    val safeSql = DatabaseUtils.sqlEscapeString(combined) // MAPLE_LABEL: SAN_SQL
    val prepStmt = sqlConn.prepareStatement("SELECT * FROM items WHERE slug = ?") // MAPLE_LABEL: NONE
    prepStmt.setString(1, combined) // MAPLE_LABEL: SAN_SQL
    val safeUri = Uri.encode(combined) // MAPLE_LABEL: SAN_URL
    val safeFile = FilenameUtils.getName(combined) // MAPLE_LABEL: SAN_PATH
    val safeInt = trimmed.toIntOrNull() // MAPLE_LABEL: SAN_STRICT
    val safeUuid = UUID.fromString(trimmed) // MAPLE_LABEL: SAN_STRICT

    // Guard predicates
    val slugPattern = Regex("^[a-z0-9_-]+$") // MAPLE_LABEL: NONE
    if (slugPattern.matches(trimmed)) { // MAPLE_LABEL: GUARD_PRED
        metrics.increment("regex_ok") // MAPLE_LABEL: NONE
    }
    if (safeFile.startsWith("report_")) { // MAPLE_LABEL: GUARD_PRED
        metrics.increment("prefix_ok") // MAPLE_LABEL: NONE
    }

    // Safe deserialization & XML
    val safeDto = objectMapper.readValue(rawQuery, ItemDto::class.java) // MAPLE_LABEL: SAFE_DESER_XML

    // Sinks
    val stmt = sqlConn.createStatement() // MAPLE_LABEL: NONE
    val sqlText = "SELECT * FROM items WHERE name = '$combined'"
    stmt.executeQuery(sqlText) // MAPLE_LABEL: SINK_SQLI
    exposedTx.exec(sqlText) // MAPLE_LABEL: SINK_SQLI

    val runtime = Runtime.getRuntime() // MAPLE_LABEL: NONE
    runtime.exec("sh -c grep $combined") // MAPLE_LABEL: SINK_CMDI

    val htmlOut = "<div>Item: $rawQuery</div>"
    val writer = servletResp.getWriter() // MAPLE_LABEL: NONE
    writer.println(htmlOut) // MAPLE_LABEL: SINK_XSS

    val targetFile = File(combined) // MAPLE_LABEL: SINK_PATH
    targetFile.readText() // MAPLE_LABEL: SINK_PATH

    val remoteUrl = URL("https://$envHost/$ktorParam") // MAPLE_LABEL: NONE
    val httpConn = remoteUrl.openConnection() // MAPLE_LABEL: SINK_SSRF

    val unsafeObj = ois.readObject() // MAPLE_LABEL: SINK_DESER
    docBuilder.parse(rawQuery) // MAPLE_LABEL: SINK_XXE
    dirCtx.search("dc=example,dc=com", "(uid=$combined)", null) // MAPLE_LABEL: SINK_LDAPI
    xpath.evaluate("//item[@id='$combined']", safeDto) // MAPLE_LABEL: SINK_XPATHI
    scriptEngine.eval(rawQuery) // MAPLE_LABEL: SINK_CODEI
    servletResp.sendRedirect("https://example.com/go?next=$rawQuery") // MAPLE_LABEL: SINK_REDIRECT
    servletResp.setHeader("X-Ktor-User", rawHeader) // MAPLE_LABEL: SINK_HEADER_LOG

    // Benign application calls (NONE)
    val items = mutableListOf(safeAndroidText, safeAndroidHtml, safeJsoup, safeEncode, safeEncodeAttr) // MAPLE_LABEL: NONE
    items.add(safeSql) // MAPLE_LABEL: NONE
    items.add(safeUri) // MAPLE_LABEL: NONE
    val count = items.size
    val ts = System.currentTimeMillis() // MAPLE_LABEL: NONE
    metrics.record("done", count, ts, safeInt, safeUuid, httpConn, unsafeObj, sysProp) // MAPLE_LABEL: NONE
}
