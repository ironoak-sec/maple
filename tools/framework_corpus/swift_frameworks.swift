// Multi-framework Swift security API corpus: Vapor, Fluent, SQLKit, GRDB, Foundation,
// WKWebView, Process, XMLParser, JSONDecoder.

import Foundation

func handleVaporAndFoundation(
    req: Request,
    sqlDb: SQLDatabase,
    grdb: Database,
    webView: WKWebView,
    urlSession: URLSession,
    ldapClient: LDAPClient,
    xmlDoc: XMLDocument,
    jsContext: JSContext,
    metrics: MetricsClient
) {
    // Sources
    let rawQuery = req.query.get(String.self, at: "q") // MAPLE_LABEL: SOURCE_HTTP
    let rawHeader = req.headers.first(name: "X-User-Id") // MAPLE_LABEL: SOURCE_HTTP
    let rawBody = req.body.string() // MAPLE_LABEL: SOURCE_HTTP
    let envVal = ProcessInfo.processInfo.environment.value(forKey: "API_URL") // MAPLE_LABEL: SOURCE_ENV_FILE

    // Propagators
    let trimmed = rawQuery.trimmingCharacters(in: .whitespacesAndNewlines) // MAPLE_LABEL: PROPAGATOR
    let lowered = trimmed.lowercased() // MAPLE_LABEL: PROPAGATOR
    let replaced = lowered.replacingOccurrences(of: " ", with: "_") // MAPLE_LABEL: PROPAGATOR
    let prefixed = replaced.appending("_v1") // MAPLE_LABEL: PROPAGATOR

    // HTML / URL / Path / SQL / Shell / Strict sanitizers
    let safeHtml = HTMLEntities.escape(rawQuery) // MAPLE_LABEL: SAN_HTML
    let safeUrl = prefixed.addingPercentEncoding(withAllowedCharacters: .urlQueryAllowed) // MAPLE_LABEL: SAN_URL
    let urlComps = URLComponents(string: envVal) // MAPLE_LABEL: SAN_URL
    let nsPath = NSString(string: prefixed) // MAPLE_LABEL: NONE
    let safeFile = nsPath.lastPathComponent() // MAPLE_LABEL: SAN_PATH
    let safeSqlBind = sqlDb.bind(prefixed) // MAPLE_LABEL: SAN_SQL
    let safeShell = ShellQuote.escape(prefixed) // MAPLE_LABEL: SAN_SHELL
    let safeInt = Int(trimmed) // MAPLE_LABEL: SAN_STRICT
    let safeUuid = UUID(uuidString: trimmed) // MAPLE_LABEL: SAN_STRICT

    // Guard predicates
    if trimmed.hasPrefix("item_") { // MAPLE_LABEL: GUARD_PRED
        metrics.increment("prefix_ok") // MAPLE_LABEL: NONE
    }
    if NSPredicate.evaluateWith(trimmed) { // MAPLE_LABEL: GUARD_PRED
        metrics.increment("predicate_ok") // MAPLE_LABEL: NONE
    }

    // Safe deserialization & XML
    let decoder = JSONDecoder() // MAPLE_LABEL: NONE
    let safeObj = decoder.decode(ProfilePayload.self, from: rawBody) // MAPLE_LABEL: SAFE_DESER_XML
    let xmlParser = XMLParser(data: rawBody) // MAPLE_LABEL: SAFE_DESER_XML

    // Sinks
    let sqlStmt = "SELECT * FROM records WHERE slug = '" + prefixed + "'"
    sqlDb.raw(sqlStmt) // MAPLE_LABEL: SINK_SQLI
    grdb.execute(sql: sqlStmt) // MAPLE_LABEL: SINK_SQLI

    let proc = Process() // MAPLE_LABEL: SINK_CMDI
    proc.launchPath = "/bin/sh"
    proc.arguments = ["-c", "grep " + prefixed]
    proc.run() // MAPLE_LABEL: SINK_CMDI

    let htmlStr = "<div>Profile: " + rawQuery + "</div>"
    webView.loadHTMLString(htmlStr, baseURL: nil) // MAPLE_LABEL: SINK_XSS

    let fileData = FileManager.default.contents(atPath: prefixed) // MAPLE_LABEL: SINK_PATH
    FileManager.default.removeItem(atPath: prefixed) // MAPLE_LABEL: SINK_PATH

    let targetUrl = URL(string: "https://internal.local/" + prefixed) // MAPLE_LABEL: NONE
    urlSession.dataTask(with: targetUrl) // MAPLE_LABEL: SINK_SSRF

    let unarchived = NSKeyedUnarchiver.unarchiveObject(with: rawBody) // MAPLE_LABEL: SINK_DESER
    xmlDoc.loadXMLString(rawBody) // MAPLE_LABEL: SINK_XXE
    ldapClient.search(base: "dc=example,dc=com", filter: "(uid=" + prefixed + ")") // MAPLE_LABEL: SINK_LDAPI
    xmlDoc.nodes(forXPath: "//user[@id='" + prefixed + "']") // MAPLE_LABEL: SINK_XPATHI
    jsContext.evaluateScript(rawBody) // MAPLE_LABEL: SINK_CODEI
    req.redirect(to: "https://example.com/" + prefixed) // MAPLE_LABEL: SINK_REDIRECT
    req.headers.replaceOrAdd(name: "X-Trace", value: rawHeader) // MAPLE_LABEL: SINK_HEADER_LOG

    // Benign application calls (NONE)
    var tags = [safeHtml, safeUrl, safeFile, safeShell]
    tags.append("ready") // MAPLE_LABEL: NONE
    let total = tags.count
    let now = Date() // MAPLE_LABEL: NONE
    metrics.record(total, now, urlComps, safeSqlBind, safeInt, safeUuid, safeObj, xmlParser, fileData, unarchived) // MAPLE_LABEL: NONE
}
