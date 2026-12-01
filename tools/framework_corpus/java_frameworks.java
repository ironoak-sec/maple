// Multi-framework Java security API corpus: Spring Boot/WebMVC/JdbcTemplate, Jakarta Servlet,
// Java Encoder, ESAPI, Apache Commons Text, Jsoup, Hibernate/JPA, SnakeYAML, Commons IO.

package com.example.security;

import java.io.File;
import java.io.ObjectInputStream;
import java.net.HttpURLConnection;
import java.net.URL;
import java.net.URLEncoder;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.sql.Connection;
import java.sql.PreparedStatement;
import java.sql.Statement;
import java.util.ArrayList;
import java.util.List;
import java.util.UUID;
import javax.naming.directory.DirContext;
import javax.script.ScriptEngine;
import javax.xml.parsers.DocumentBuilder;
import javax.xml.xpath.XPath;

public class FrameworkCorpusController {

    public void handleServletAndSpring(
            HttpServletRequest request,
            HttpServletResponse response,
            JdbcTemplate jdbcTemplate,
            Connection sqlConn,
            EntityManager entityManager,
            Encoder esapiEncoder,
            DirContext dirContext,
            XPath xpath,
            DocumentBuilder docBuilder,
            ScriptEngine scriptEngine,
            ObjectInputStream ois,
            MetricsRegistry metrics) throws Exception {

        // Sources
        String rawUser = request.getParameter("user"); // MAPLE_LABEL: SOURCE_HTTP
        String rawHeader = request.getHeader("X-Forwarded-User"); // MAPLE_LABEL: SOURCE_HTTP
        String rawQuery = request.getQueryString(); // MAPLE_LABEL: SOURCE_HTTP
        String envMode = System.getenv("RUNTIME_ENV"); // MAPLE_LABEL: SOURCE_ENV_FILE
        String propPath = System.getProperty("app.data.dir"); // MAPLE_LABEL: SOURCE_ENV_FILE

        // Propagators
        String trimmed = rawUser.trim(); // MAPLE_LABEL: PROPAGATOR
        String lowered = trimmed.toLowerCase(); // MAPLE_LABEL: PROPAGATOR
        String replaced = lowered.replace(" ", "_"); // MAPLE_LABEL: PROPAGATOR
        String combined = replaced.concat("_v1"); // MAPLE_LABEL: PROPAGATOR

        // HTML Sanitizers (Java Encoder, ESAPI, Apache Commons Text, Jsoup)
        String encHtml = Encode.forHtml(rawUser); // MAPLE_LABEL: SAN_HTML
        String encAttr = Encode.forHtmlAttribute(rawUser); // MAPLE_LABEL: SAN_HTML
        String encJs = Encode.forJavaScript(rawUser); // MAPLE_LABEL: SAN_HTML
        String encUri = Encode.forUriComponent(rawUser); // MAPLE_LABEL: SAN_URL
        String esapiHtml = esapiEncoder.encodeForHTML(rawUser); // MAPLE_LABEL: SAN_HTML
        String commonsHtml = StringEscapeUtils.escapeHtml4(rawUser); // MAPLE_LABEL: SAN_HTML
        String commonsJs = StringEscapeUtils.escapeEcmaScript(rawUser); // MAPLE_LABEL: SAN_HTML
        String commonsXml = StringEscapeUtils.escapeXml11(rawUser); // MAPLE_LABEL: SAN_HTML
        Safelist basicList = Safelist.basic(); // MAPLE_LABEL: NONE
        String jsoupClean = Jsoup.clean(rawUser, basicList); // MAPLE_LABEL: SAN_HTML

        // SQL / Shell / Path / URL / Strict sanitizers
        String esapiSql = esapiEncoder.encodeForSQL(null, combined); // MAPLE_LABEL: SAN_SQL
        String esapiLdap = esapiEncoder.encodeForLDAP(combined); // MAPLE_LABEL: SAN_STRICT
        String esapiOs = esapiEncoder.encodeForOS(null, combined); // MAPLE_LABEL: SAN_SHELL
        PreparedStatement prepStmt = sqlConn.prepareStatement("SELECT * FROM users WHERE name = ?"); // MAPLE_LABEL: NONE
        prepStmt.setString(1, combined); // MAPLE_LABEL: SAN_SQL
        String safeFile = FilenameUtils.getName(rawUser); // MAPLE_LABEL: SAN_PATH
        String safeUrl = URLEncoder.encode(rawUser, StandardCharsets.UTF_8); // MAPLE_LABEL: SAN_URL
        int parsedId = Integer.parseInt(trimmed); // MAPLE_LABEL: SAN_STRICT
        UUID parsedUuid = UUID.fromString(trimmed); // MAPLE_LABEL: SAN_STRICT

        // Guard predicates
        if (StringUtils.isAlphanumeric(trimmed)) { // MAPLE_LABEL: GUARD_PRED
            metrics.count("alnum_ok"); // MAPLE_LABEL: NONE
        }
        if (trimmed.matches("^[a-zA-Z0-9_-]+$")) { // MAPLE_LABEL: GUARD_PRED
            metrics.count("regex_ok"); // MAPLE_LABEL: NONE
        }

        // Safe deserialization & XML
        SafeConstructor safeCtor = new SafeConstructor();
        Yaml safeYaml = new Yaml(safeCtor);
        Object safeDoc = safeYaml.load(rawQuery); // MAPLE_LABEL: SAFE_DESER_XML
        ObjectMapper mapper = new ObjectMapper();
        UserDto dto = mapper.readValue(rawQuery, UserDto.class); // MAPLE_LABEL: SAFE_DESER_XML

        // Sinks
        Statement stmt = sqlConn.createStatement(); // MAPLE_LABEL: NONE
        String sqlText = "SELECT * FROM users WHERE username = '" + combined + "'";
        stmt.executeQuery(sqlText); // MAPLE_LABEL: SINK_SQLI
        jdbcTemplate.queryForList(sqlText); // MAPLE_LABEL: SINK_SQLI
        entityManager.createQuery("SELECT u FROM User u WHERE u.name = '" + combined + "'"); // MAPLE_LABEL: SINK_SQLI

        Runtime rt = Runtime.getRuntime(); // MAPLE_LABEL: NONE
        rt.exec("sh -c grep " + combined); // MAPLE_LABEL: SINK_CMDI

        PrintWriter writer = response.getWriter(); // MAPLE_LABEL: NONE
        String htmlOut = "<div>Profile: " + rawUser + "</div>";
        writer.println(htmlOut); // MAPLE_LABEL: SINK_XSS

        Path uploadPath = Paths.get(propPath, rawUser); // MAPLE_LABEL: SINK_PATH
        Files.readAllBytes(uploadPath); // MAPLE_LABEL: SINK_PATH
        File uploadFile = new File(rawUser);
        Files.deleteIfExists(uploadPath); // MAPLE_LABEL: SINK_PATH

        URL remoteUrl = new URL("https://service.internal/" + combined);
        HttpURLConnection httpConn = (HttpURLConnection) remoteUrl.openConnection(); // MAPLE_LABEL: SINK_SSRF

        Object unsafeObj = ois.readObject(); // MAPLE_LABEL: SINK_DESER
        docBuilder.parse(rawQuery); // MAPLE_LABEL: SINK_XXE
        dirContext.search("ou=people,dc=example,dc=com", "(uid=" + combined + ")", null); // MAPLE_LABEL: SINK_LDAPI
        xpath.evaluate("//user[@id='" + combined + "']", safeDoc); // MAPLE_LABEL: SINK_XPATHI
        scriptEngine.eval(rawUser); // MAPLE_LABEL: SINK_CODEI
        response.sendRedirect("https://example.com/next?u=" + rawUser); // MAPLE_LABEL: SINK_REDIRECT
        response.setHeader("X-User-Tag", rawHeader); // MAPLE_LABEL: SINK_HEADER_LOG

        // Benign business logic calls (NONE)
        List<String> tags = new ArrayList<>();
        tags.add(encHtml); // MAPLE_LABEL: NONE
        tags.add(encAttr); // MAPLE_LABEL: NONE
        tags.add(encJs); // MAPLE_LABEL: NONE
        tags.add(encUri); // MAPLE_LABEL: NONE
        tags.add(esapiHtml); // MAPLE_LABEL: NONE
        tags.add(commonsHtml); // MAPLE_LABEL: NONE
        tags.add(commonsJs); // MAPLE_LABEL: NONE
        tags.add(commonsXml); // MAPLE_LABEL: NONE
        tags.add(jsoupClean); // MAPLE_LABEL: NONE
        tags.add(esapiSql); // MAPLE_LABEL: NONE
        tags.add(esapiLdap); // MAPLE_LABEL: NONE
        tags.add(esapiOs); // MAPLE_LABEL: NONE
        tags.add(safeFile); // MAPLE_LABEL: NONE
        tags.add(safeUrl); // MAPLE_LABEL: NONE
        int listSize = tags.size(); // MAPLE_LABEL: NONE
        long ts = System.currentTimeMillis(); // MAPLE_LABEL: NONE
        metrics.recordTiming("servlet.done", ts, listSize, parsedId, parsedUuid, dto, uploadFile, httpConn, unsafeObj, envMode); // MAPLE_LABEL: NONE
    }
}
