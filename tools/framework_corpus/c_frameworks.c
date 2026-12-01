/* Multi-framework C security API corpus: POSIX/glibc, libpq, SQLite3, libcurl, libxml2, OpenLDAP. */

#include <ctype.h>
#include <libgen.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void handle_posix_and_c_libs(
    PGconn *pg_conn,
    sqlite3 *sq_db,
    sqlite3_stmt *sq_stmt,
    CURL *curl_handle,
    LDAP *ldap_handle,
    xmlXPathContextPtr xpath_ctx,
    HttpRequest *http_req,
    HttpResponse *http_res,
    Metrics *metrics
) {
    char query_buf[512];
    char cmd_buf[512];
    char html_buf[512];
    char url_buf[512];
    char *endptr = NULL;

    /* Sources */
    const char *raw_query = http_get_param(http_req, "q"); // MAPLE_LABEL: SOURCE_HTTP
    const char *raw_header = http_get_header(http_req, "X-User"); // MAPLE_LABEL: SOURCE_HTTP
    const char *env_host = getenv("API_HOST"); // MAPLE_LABEL: SOURCE_ENV_FILE
    char stdin_buf[256];
    fgets(stdin_buf, sizeof(stdin_buf), stdin); // MAPLE_LABEL: SOURCE_ENV_FILE

    /* Propagators */
    char *dup_val = strdup(raw_query); // MAPLE_LABEL: PROPAGATOR
    strncpy(query_buf, dup_val, sizeof(query_buf) - 1); // MAPLE_LABEL: PROPAGATOR
    strncat(query_buf, "_c", 3); // MAPLE_LABEL: PROPAGATOR

    /* SQL / URL / Path / HTML / Shell / Strict sanitizers */
    char *pg_lit = PQescapeLiteral(pg_conn, query_buf, strlen(query_buf)); // MAPLE_LABEL: SAN_SQL
    char *pg_ident = PQescapeIdentifier(pg_conn, query_buf, strlen(query_buf)); // MAPLE_LABEL: SAN_SQL
    sqlite3_bind_text(sq_stmt, 1, query_buf, -1, SQLITE_TRANSIENT); // MAPLE_LABEL: SAN_SQL
    char *sq_safe = sqlite3_mprintf("SELECT * FROM users WHERE name = %Q", query_buf); // MAPLE_LABEL: SAN_SQL
    const char *params[1] = { query_buf };
    PQexecParams(pg_conn, "SELECT * FROM users WHERE name = $1", 1, NULL, params, NULL, NULL, 0); // MAPLE_LABEL: SAN_SQL
    char *curl_esc = curl_easy_escape(curl_handle, query_buf, 0); // MAPLE_LABEL: SAN_URL
    char *safe_base = basename(dup_val); // MAPLE_LABEL: SAN_PATH
    char *safe_html = html_escape_alloc(raw_query); // MAPLE_LABEL: SAN_HTML
    char *safe_sh = shell_escape_arg(query_buf); // MAPLE_LABEL: SAN_SHELL
    long strict_long = strtol(raw_query, &endptr, 10); // MAPLE_LABEL: SAN_STRICT
    int strict_int = atoi(raw_query); // MAPLE_LABEL: SAN_STRICT

    /* Guard predicates */
    if (isalnum((unsigned char)raw_query[0])) { // MAPLE_LABEL: GUARD_PRED
        metrics_inc(metrics, "alnum_ok"); // MAPLE_LABEL: NONE
    }
    if (strncmp(safe_base, "report_", 7) == 0) { // MAPLE_LABEL: GUARD_PRED
        metrics_inc(metrics, "prefix_ok"); // MAPLE_LABEL: NONE
    }

    /* Safe deserialization & XML */
    cJSON *safe_json = cJSON_Parse(raw_query); // MAPLE_LABEL: SAFE_DESER_XML

    /* Sinks */
    snprintf(query_buf, sizeof(query_buf), "SELECT * FROM users WHERE name = '%s'", raw_query); // MAPLE_LABEL: PROPAGATOR
    PQexec(pg_conn, query_buf); // MAPLE_LABEL: SINK_SQLI
    sqlite3_exec(sq_db, query_buf, NULL, NULL, NULL); // MAPLE_LABEL: SINK_SQLI

    snprintf(cmd_buf, sizeof(cmd_buf), "sh -c grep %s", raw_query); // MAPLE_LABEL: PROPAGATOR
    system(cmd_buf); // MAPLE_LABEL: SINK_CMDI
    FILE *pipe_fp = popen(cmd_buf, "r"); // MAPLE_LABEL: SINK_CMDI

    snprintf(html_buf, sizeof(html_buf), "<div>Hello %s</div>", raw_query); // MAPLE_LABEL: PROPAGATOR
    http_write_html(http_res, html_buf); // MAPLE_LABEL: SINK_XSS

    FILE *data_fp = fopen(raw_query, "r"); // MAPLE_LABEL: SINK_PATH
    remove(raw_query); // MAPLE_LABEL: SINK_PATH

    snprintf(url_buf, sizeof(url_buf), "https://%s/%s", env_host, raw_query); // MAPLE_LABEL: PROPAGATOR
    curl_easy_setopt(curl_handle, CURLOPT_URL, url_buf); // MAPLE_LABEL: SINK_SSRF
    curl_easy_perform(curl_handle); // MAPLE_LABEL: SINK_SSRF

    xmlReadMemory(raw_query, strlen(raw_query), "noname.xml", NULL, XML_PARSE_NOENT); // MAPLE_LABEL: SINK_XXE
    ldap_search_ext_s(ldap_handle, "dc=example,dc=com", LDAP_SCOPE_SUBTREE, raw_query, NULL, 0, NULL, NULL, NULL, 0, NULL); // MAPLE_LABEL: SINK_LDAPI
    xmlXPathEvalExpression(raw_query, xpath_ctx); // MAPLE_LABEL: SINK_XPATHI
    dlopen(raw_query, RTLD_LAZY); // MAPLE_LABEL: SINK_CODEI
    http_send_redirect(http_res, url_buf); // MAPLE_LABEL: SINK_REDIRECT
    http_set_header(http_res, "X-Trace", raw_header); // MAPLE_LABEL: SINK_HEADER_LOG

    /* Benign application calls (NONE) */
    size_t n = strlen(safe_base); // MAPLE_LABEL: NONE
    memset(stdin_buf, 0, sizeof(stdin_buf)); // MAPLE_LABEL: NONE
    metrics_record(metrics, n, strict_long, strict_int, pg_lit, pg_ident, sq_safe, curl_esc, safe_html, safe_sh, safe_json); // MAPLE_LABEL: NONE
    if (pipe_fp != NULL) {
        pclose(pipe_fp); // MAPLE_LABEL: NONE
    }
    if (data_fp != NULL) {
        fclose(data_fp); // MAPLE_LABEL: NONE
    }
    free(dup_val); // MAPLE_LABEL: NONE
}
