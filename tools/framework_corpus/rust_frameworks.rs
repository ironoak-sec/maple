// Multi-framework Rust security API corpus: Axum, Actix-web, Rocket, ammonia, html_escape,
// shell_escape, urlencoding, sqlx, Diesel, SeaORM, std::process::Command, std::fs, uuid.

use std::collections::HashMap;
use std::env;
use std::fs;
use std::path::Path;
use std::process::Command;

pub fn axum_actix_rocket_handlers(
    axum_headers: &HeaderMap,
    actix_req: &HttpRequest,
    rocket_cookies: &CookieJar,
    pg_pool: &PgPool,
    diesel_conn: &mut PgConnection,
    sea_db: &DatabaseConnection,
    http_client: &ReqwestClient,
    ldap_conn: &mut LdapConn,
    xpath_ctx: &XPathContext,
    xml_reader: &XmlParser,
    js_engine: &ScriptEngine,
    metrics: &MetricsSink,
) {
    // Sources
    let raw_hdr = axum_headers.get("x-user-id"); // MAPLE_LABEL: SOURCE_HTTP
    let actix_q = actix_req.query_string(); // MAPLE_LABEL: SOURCE_HTTP
    let cookie_tok = rocket_cookies.get("session"); // MAPLE_LABEL: SOURCE_HTTP
    let env_url = env::var("UPSTREAM_URL"); // MAPLE_LABEL: SOURCE_ENV_FILE
    let cli_args = env::args(); // MAPLE_LABEL: SOURCE_ENV_FILE

    // Propagators
    let trimmed = actix_q.trim(); // MAPLE_LABEL: PROPAGATOR
    let lowered = trimmed.to_lowercase(); // MAPLE_LABEL: PROPAGATOR
    let replaced = lowered.replace(" ", "_"); // MAPLE_LABEL: PROPAGATOR
    let owned = replaced.to_string(); // MAPLE_LABEL: PROPAGATOR

    // HTML sanitizers (ammonia, html_escape)
    let safe_ammonia = ammonia::clean(actix_q); // MAPLE_LABEL: SAN_HTML
    let safe_text = html_escape::encode_text(actix_q); // MAPLE_LABEL: SAN_HTML
    let safe_attr = html_escape::encode_double_quoted_attribute(actix_q); // MAPLE_LABEL: SAN_HTML
    let safe_script = html_escape::encode_script(actix_q); // MAPLE_LABEL: SAN_HTML

    // Shell / URL / Path / SQL / Strict sanitizers
    let safe_shell = shell_escape::escape(owned.as_str()); // MAPLE_LABEL: SAN_SHELL
    let safe_url = urlencoding::encode(&owned); // MAPLE_LABEL: SAN_URL
    let raw_path = Path::new(&owned); // MAPLE_LABEL: NONE
    let safe_fname = raw_path.file_name(); // MAPLE_LABEL: SAN_PATH
    let safe_query = sqlx::query("SELECT id FROM users WHERE slug = $1"); // MAPLE_LABEL: SAN_SQL
    let bound_query = safe_query.bind(&owned); // MAPLE_LABEL: SAN_SQL
    let parsed_uuid = uuid::Uuid::parse_str(trimmed); // MAPLE_LABEL: SAN_STRICT
    let parsed_id = trimmed.parse::<i64>(); // MAPLE_LABEL: SAN_STRICT

    // Guard predicates
    if regex_ident.is_match(trimmed) { // MAPLE_LABEL: GUARD_PRED
        metrics.increment("regex_ok"); // MAPLE_LABEL: NONE
    }
    if safe_url.starts_with("user_") { // MAPLE_LABEL: GUARD_PRED
        metrics.increment("prefix_ok"); // MAPLE_LABEL: NONE
    }

    // Safe deserialization & XML
    let safe_json = serde_json::from_str(&owned); // MAPLE_LABEL: SAFE_DESER_XML
    let safe_toml = toml::from_str(&owned); // MAPLE_LABEL: SAFE_DESER_XML
    let safe_xml = roxmltree::Document::parse(&owned); // MAPLE_LABEL: SAFE_DESER_XML

    // Sinks
    let raw_sql = format!("SELECT * FROM accounts WHERE name = '{}'", owned);
    let _ = sqlx::raw_sql(&raw_sql); // MAPLE_LABEL: SINK_SQLI
    let _ = diesel::sql_query(&raw_sql); // MAPLE_LABEL: SINK_SQLI
    let _ = sea_db.execute_unprepared(&raw_sql); // MAPLE_LABEL: SINK_SQLI
    let _ = pg_pool.execute(&raw_sql); // MAPLE_LABEL: SINK_SQLI

    let bash_arg = format!("sh -c grep {}", owned);
    let mut cmd = Command::new("sh"); // MAPLE_LABEL: SINK_CMDI
    cmd.arg("-c"); // MAPLE_LABEL: NONE
    cmd.arg(&bash_arg); // MAPLE_LABEL: SINK_CMDI

    let html_doc = format!("<div>Hello {}</div>", actix_q);
    let _ = axum::response::Html(html_doc); // MAPLE_LABEL: SINK_XSS

    let _ = fs::read_to_string(&owned); // MAPLE_LABEL: SINK_PATH
    let _ = fs::remove_file(&owned); // MAPLE_LABEL: SINK_PATH

    let target_url = format!("https://internal.service/{}", owned);
    let _ = http_client.get(&target_url); // MAPLE_LABEL: SINK_SSRF

    let _ = bincode::deserialize(&owned); // MAPLE_LABEL: SINK_DESER
    let _ = xml_reader.parse_string(&owned); // MAPLE_LABEL: SINK_XXE
    let _ = ldap_conn.search("dc=example,dc=com", &owned); // MAPLE_LABEL: SINK_LDAPI
    let _ = xpath_ctx.evaluate(&owned); // MAPLE_LABEL: SINK_XPATHI
    let _ = js_engine.eval(&owned); // MAPLE_LABEL: SINK_CODEI
    let _ = axum::response::Redirect::temporary(&target_url); // MAPLE_LABEL: SINK_REDIRECT
    let _ = response_headers.insert("X-Audit", raw_hdr); // MAPLE_LABEL: SINK_HEADER_LOG

    // Benign application calls (NONE)
    let mut cache: HashMap<String, usize> = HashMap::new(); // MAPLE_LABEL: NONE
    cache.insert(String::from("items"), 42); // MAPLE_LABEL: NONE
    let count = cache.len(); // MAPLE_LABEL: NONE
    let cap = safe_ammonia.len(); // MAPLE_LABEL: NONE
    metrics.record_batch(count, cap, safe_text, safe_attr, safe_script, safe_shell, safe_fname, bound_query, parsed_uuid, parsed_id, safe_json, safe_toml, safe_xml, diesel_conn, cookie_tok, env_url, cli_args); // MAPLE_LABEL: NONE
}
