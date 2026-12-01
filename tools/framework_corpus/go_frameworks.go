// Multi-framework Go security API corpus: net/http, Gin, Echo, Fiber, bluemonday,
// html/template, database/sql, GORM, sqlx, os/exec, encoding/json, gopkg.in/yaml.

package corpus

import (
	"database/sql"
	"encoding/json"
	"encoding/xml"
	"fmt"
	"html"
	"html/template"
	"net/http"
	"net/url"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
)

func HandleNetHttpAndFrameworks(
	w http.ResponseWriter,
	r *http.Request,
	ginCtx *GinContext,
	echoCtx EchoContext,
	fiberCtx *FiberCtx,
	db *sql.DB,
	gormDB *GormDB,
	sqlxDB *SqlxDB,
	ldapConn *LdapConn,
	xpathDoc *XPathNode,
	scriptVm *JsRuntime,
	metrics *MetricsClient,
) {
	// Sources
	rawQ := r.FormValue("query") // MAPLE_LABEL: SOURCE_HTTP
	rawHdr := r.Header.Get("X-Request-User") // MAPLE_LABEL: SOURCE_HTTP
	ginParam := ginCtx.Query("item") // MAPLE_LABEL: SOURCE_HTTP
	echoParam := echoCtx.QueryParam("filter") // MAPLE_LABEL: SOURCE_HTTP
	fiberParam := fiberCtx.Query("tab") // MAPLE_LABEL: SOURCE_HTTP
	envVal := os.Getenv("SERVICE_TOKEN") // MAPLE_LABEL: SOURCE_ENV_FILE

	// Propagators
	trimmed := strings.TrimSpace(rawQ) // MAPLE_LABEL: PROPAGATOR
	lowered := strings.ToLower(trimmed) // MAPLE_LABEL: PROPAGATOR
	joined := strings.Join([]string{lowered, ginParam}, "_") // MAPLE_LABEL: PROPAGATOR
	replaced := strings.ReplaceAll(joined, ";", "") // MAPLE_LABEL: PROPAGATOR

	// HTML Sanitizers (bluemonday, stdlib html, html/template)
	strictPol := bluemonday.StrictPolicy() // MAPLE_LABEL: NONE
	safeStrict := strictPol.Sanitize(rawQ) // MAPLE_LABEL: SAN_HTML
	ugcPol := bluemonday.UGCPolicy() // MAPLE_LABEL: NONE
	safeUgc := ugcPol.Sanitize(rawQ) // MAPLE_LABEL: SAN_HTML
	safeEsc := html.EscapeString(rawQ) // MAPLE_LABEL: SAN_HTML
	safeTpl := template.HTMLEscapeString(rawQ) // MAPLE_LABEL: SAN_HTML
	safeJs := template.JSEscapeString(rawQ) // MAPLE_LABEL: SAN_HTML

	// URL / Path / Shell / SQL / Strict sanitizers
	safeQEsc := url.QueryEscape(replaced) // MAPLE_LABEL: SAN_URL
	safePEsc := url.PathEscape(replaced) // MAPLE_LABEL: SAN_URL
	safeBase := filepath.Base(replaced) // MAPLE_LABEL: SAN_PATH
	safeClean := filepath.Clean(replaced) // MAPLE_LABEL: SAN_PATH
	safeShell := shellescape.Quote(replaced) // MAPLE_LABEL: SAN_SHELL
	safeIdent := pq.QuoteIdentifier(replaced) // MAPLE_LABEL: SAN_SQL
	parsedNum := strconv.Atoi(trimmed) // MAPLE_LABEL: SAN_STRICT
	parsedUid := uuid.Parse(trimmed) // MAPLE_LABEL: SAN_STRICT

	// Guard predicates
	okRegex := regexp.MatchString("^[a-z0-9_-]+$", trimmed) // MAPLE_LABEL: GUARD_PRED
	if okRegex {
		metrics.Inc("regex_pass") // MAPLE_LABEL: NONE
	}
	okPrefix := strings.HasPrefix(safeClean, "/srv/public/") // MAPLE_LABEL: GUARD_PRED
	if okPrefix {
		metrics.Inc("prefix_pass") // MAPLE_LABEL: NONE
	}

	// Safe deserialization & XML
	var cfgPayload map[string]string
	_ = json.Unmarshal([]byte(rawQ), &cfgPayload) // MAPLE_LABEL: SAFE_DESER_XML
	_ = yaml.Unmarshal([]byte(rawQ), &cfgPayload) // MAPLE_LABEL: SAFE_DESER_XML
	_ = xml.Unmarshal([]byte(rawQ), &cfgPayload) // MAPLE_LABEL: SAFE_DESER_XML

	// Sinks
	sqlStmt := "SELECT id, name FROM records WHERE slug = '" + replaced + "'"
	db.Query(sqlStmt) // MAPLE_LABEL: SINK_SQLI
	gormDB.Raw(sqlStmt) // MAPLE_LABEL: SINK_SQLI
	sqlxDB.Exec(sqlStmt) // MAPLE_LABEL: SINK_SQLI

	cmdStr := "sh -c grep " + replaced
	_ = exec.Command("sh", "-c", cmdStr) // MAPLE_LABEL: SINK_CMDI

	htmlBody := "<div>Welcome " + rawQ + "</div>"
	fmt.Fprintf(w, htmlBody) // MAPLE_LABEL: SINK_XSS
	w.Write([]byte(htmlBody)) // MAPLE_LABEL: SINK_XSS

	os.ReadFile(replaced) // MAPLE_LABEL: SINK_PATH
	os.Open(replaced) // MAPLE_LABEL: SINK_PATH

	targetUrl := "https://api.internal.local/" + echoParam
	http.Get(targetUrl) // MAPLE_LABEL: SINK_SSRF

	_ = gobDecoder.Decode(&cfgPayload) // MAPLE_LABEL: SINK_DESER
	_ = libxmlParser.ParseString(rawQ) // MAPLE_LABEL: SINK_XXE
	ldapConn.Search("(uid=" + replaced + ")") // MAPLE_LABEL: SINK_LDAPI
	_ = xpathDoc.Find("//item[@name='" + replaced + "']") // MAPLE_LABEL: SINK_XPATHI
	scriptVm.RunString(fiberParam) // MAPLE_LABEL: SINK_CODEI
	http.Redirect(w, r, targetUrl, http.StatusFound) // MAPLE_LABEL: SINK_REDIRECT
	respHdr := w.Header() // MAPLE_LABEL: NONE
	respHdr.Set("X-Echo-User", rawHdr) // MAPLE_LABEL: SINK_HEADER_LOG

	// Benign application calls (NONE)
	summary := []string{safeStrict, safeUgc, safeEsc, safeTpl, safeJs, safeQEsc, safePEsc, safeBase, safeShell, safeIdent}
	outBytes := json.Marshal(summary) // MAPLE_LABEL: NONE
	nBytes := len(outBytes) // MAPLE_LABEL: NONE
	metrics.Record("done", nBytes, parsedNum, parsedUid, envVal) // MAPLE_LABEL: NONE
}
