<?php
// Multi-framework PHP security API corpus: Laravel, Symfony, WordPress, Doctrine, PDO, mysqli, PHP stdlib.

function handleFrameworksAndSanitizers(
    Request $request,
    HtmlSanitizer $htmlSanitizer,
    PDO $pdo,
    mysqli $mysqli,
    wpdb $wpdb,
    $ldapConn,
    DOMXPath $xpath,
    Metrics $metrics
) {
    // Sources
    $rawQuery = $request->input("query"); // MAPLE_LABEL: SOURCE_HTTP
    $rawHeader = $request->header("X-User-Id"); // MAPLE_LABEL: SOURCE_HTTP
    $rawCookie = $request->cookie("session_id"); // MAPLE_LABEL: SOURCE_HTTP
    $envMode = getenv("APP_ENV"); // MAPLE_LABEL: SOURCE_ENV_FILE
    $stdinVal = fgets(STDIN); // MAPLE_LABEL: SOURCE_ENV_FILE

    // Propagators
    $trimmed = trim($rawQuery); // MAPLE_LABEL: PROPAGATOR
    $lowered = strtolower($trimmed); // MAPLE_LABEL: PROPAGATOR
    $replaced = str_replace(" ", "_", $lowered); // MAPLE_LABEL: PROPAGATOR
    $substrVal = substr($replaced, 0, 64); // MAPLE_LABEL: PROPAGATOR

    // HTML Sanitizers (Laravel, Symfony, WordPress, PHP stdlib)
    $safeLaravel = e($rawQuery); // MAPLE_LABEL: SAN_HTML
    $safeSymfony = $htmlSanitizer->sanitize($rawQuery); // MAPLE_LABEL: SAN_HTML
    $safeWpHtml = esc_html($rawQuery); // MAPLE_LABEL: SAN_HTML
    $safeWpAttr = esc_attr($rawQuery); // MAPLE_LABEL: SAN_HTML
    $safeWpJs = esc_js($rawQuery); // MAPLE_LABEL: SAN_HTML
    $safeWpArea = esc_textarea($rawQuery); // MAPLE_LABEL: SAN_HTML
    $safeWpKses = wp_kses($rawQuery, []); // MAPLE_LABEL: SAN_HTML
    $safeWpPost = wp_kses_post($rawQuery); // MAPLE_LABEL: SAN_HTML
    $safeWpText = sanitize_text_field($rawQuery); // MAPLE_LABEL: SAN_HTML
    $safeSpecial = htmlspecialchars($rawQuery, ENT_QUOTES, "UTF-8"); // MAPLE_LABEL: SAN_HTML
    $safeEnt = htmlentities($rawQuery, ENT_QUOTES, "UTF-8"); // MAPLE_LABEL: SAN_HTML
    $safeStrip = strip_tags($rawQuery); // MAPLE_LABEL: SAN_HTML

    // SQL / Shell / Path / URL / Strict sanitizers
    $safeSqlPdo = $pdo->quote($substrVal); // MAPLE_LABEL: SAN_SQL
    $safeSqlMysqli = mysqli_real_escape_string($mysqli, $substrVal); // MAPLE_LABEL: SAN_SQL
    $safeWpSql = $wpdb->prepare("SELECT * FROM wp_users WHERE user_login = %s", $substrVal); // MAPLE_LABEL: SAN_SQL
    $safeShArg = escapeshellarg($substrVal); // MAPLE_LABEL: SAN_SHELL
    $safeShCmd = escapeshellcmd($substrVal); // MAPLE_LABEL: SAN_SHELL
    $safeBase = basename($substrVal); // MAPLE_LABEL: SAN_PATH
    $safeWpFile = sanitize_file_name($substrVal); // MAPLE_LABEL: SAN_PATH
    $safeWpUrl = esc_url($substrVal); // MAPLE_LABEL: SAN_URL
    $safeUrlEnc = urlencode($substrVal); // MAPLE_LABEL: SAN_URL
    $safeRawUrl = rawurlencode($substrVal); // MAPLE_LABEL: SAN_URL
    $safeSlug = Str::slug($substrVal); // MAPLE_LABEL: SAN_STRICT
    $safeInt = intval($trimmed); // MAPLE_LABEL: SAN_STRICT
    $safeFilter = filter_var($trimmed, FILTER_SANITIZE_NUMBER_INT); // MAPLE_LABEL: SAN_STRICT

    // Guard predicates
    if (ctype_alnum($trimmed)) { // MAPLE_LABEL: GUARD_PRED
        $metrics->inc("alnum_ok"); // MAPLE_LABEL: NONE
    }
    if (preg_match("/^[a-z0-9_-]+$/", $trimmed)) { // MAPLE_LABEL: GUARD_PRED
        $metrics->inc("regex_ok"); // MAPLE_LABEL: NONE
    }

    // Safe deserialization & XML
    $safeJson = json_decode($rawQuery, true); // MAPLE_LABEL: SAFE_DESER_XML

    // Sinks
    $sqlQuery = "SELECT * FROM users WHERE name = '" . $substrVal . "'";
    DB::select($sqlQuery); // MAPLE_LABEL: SINK_SQLI
    $pdo->query($sqlQuery); // MAPLE_LABEL: SINK_SQLI
    mysqli_query($mysqli, $sqlQuery); // MAPLE_LABEL: SINK_SQLI

    $cmdLine = "sh -c grep " . $substrVal;
    shell_exec($cmdLine); // MAPLE_LABEL: SINK_CMDI
    system($cmdLine); // MAPLE_LABEL: SINK_CMDI

    $htmlOut = "<div>Hello " . $rawQuery . "</div>";
    printf($htmlOut); // MAPLE_LABEL: SINK_XSS

    file_get_contents($substrVal); // MAPLE_LABEL: SINK_PATH
    unlink($substrVal); // MAPLE_LABEL: SINK_PATH

    $targetUrl = "https://internal.local/" . $substrVal;
    $ch = curl_init($targetUrl); // MAPLE_LABEL: SINK_SSRF
    curl_exec($ch); // MAPLE_LABEL: SINK_SSRF

    unserialize($rawQuery); // MAPLE_LABEL: SINK_DESER
    simplexml_load_string($rawQuery); // MAPLE_LABEL: SINK_XXE
    ldap_search($ldapConn, "dc=example,dc=com", "(uid=" . $substrVal . ")"); // MAPLE_LABEL: SINK_LDAPI
    $xpath->query("//account[@id='" . $substrVal . "']"); // MAPLE_LABEL: SINK_XPATHI
    eval($rawQuery); // MAPLE_LABEL: SINK_CODEI
    header("Location: " . $targetUrl); // MAPLE_LABEL: SINK_REDIRECT
    header("X-Audit-User: " . $rawHeader); // MAPLE_LABEL: SINK_HEADER_LOG

    // Benign application calls (NONE)
    $items = [$safeLaravel, $safeSymfony, $safeWpHtml, $safeWpAttr, $safeWpJs, $safeWpArea];
    array_push($items, $safeWpKses); // MAPLE_LABEL: NONE
    $total = count($items); // MAPLE_LABEL: NONE
    $encoded = json_encode($items); // MAPLE_LABEL: NONE
    $metrics->record($encoded, $total, $safeWpPost, $safeWpText, $safeSpecial, $safeEnt, $safeStrip, $safeSqlPdo, $safeSqlMysqli, $safeWpSql, $safeShArg, $safeShCmd, $safeBase, $safeWpFile, $safeWpUrl, $safeUrlEnc, $safeRawUrl, $safeSlug, $safeInt, $safeFilter, $safeJson, $rawCookie, $envMode, $stdinVal); // MAPLE_LABEL: NONE
}
