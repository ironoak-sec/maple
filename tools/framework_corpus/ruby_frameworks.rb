# Multi-framework Ruby security API corpus: Rails (ActionController, ActiveRecord, ActionView, ERB::Util),
# Sinatra, CGI, URI, Sanitize, Loofah, Shellwords, YAML, Nokogiri, Marshal.

require "cgi"
require "erb"
require "fileutils"
require "json"
require "net/http"
require "open3"
require "shellwords"
require "uri"
require "yaml"

class SecurityCorpusController
  def handle_rails_and_sinatra(request, response, conn, ldap_conn, xml_doc, metrics)
    # Sources
    raw_param = params.fetch(:query) # MAPLE_LABEL: SOURCE_HTTP
    raw_header = request.headers.fetch("X-User-Token") # MAPLE_LABEL: SOURCE_HTTP
    raw_cookie = cookies.fetch(:sid) # MAPLE_LABEL: SOURCE_HTTP
    env_host = ENV.fetch("API_HOST") # MAPLE_LABEL: SOURCE_ENV_FILE
    cli_val = ARGV.first() # MAPLE_LABEL: SOURCE_ENV_FILE

    # Propagators
    trimmed = raw_param.strip() # MAPLE_LABEL: PROPAGATOR
    lowered = trimmed.downcase() # MAPLE_LABEL: PROPAGATOR
    replaced = lowered.gsub(" ", "_") # MAPLE_LABEL: PROPAGATOR
    sliced = replaced.slice(0, 48) # MAPLE_LABEL: PROPAGATOR

    # HTML Sanitizers (Rails ActionView, ERB::Util, CGI, Sanitize, Loofah)
    safe_av = ActionView::Helpers::SanitizeHelper.sanitize(raw_param) # MAPLE_LABEL: SAN_HTML
    safe_erb = ERB::Util.html_escape(raw_param) # MAPLE_LABEL: SAN_HTML
    safe_h = h(raw_param) # MAPLE_LABEL: SAN_HTML
    safe_cgi = CGI.escapeHTML(raw_param) # MAPLE_LABEL: SAN_HTML
    safe_frag = Sanitize.fragment(raw_param) # MAPLE_LABEL: SAN_HTML
    safe_loofah = Loofah.fragment(raw_param) # MAPLE_LABEL: SAN_HTML

    # SQL / Shell / Path / URL / Strict sanitizers
    safe_sql_arr = ActiveRecord::Base.sanitize_sql_array(["SELECT * FROM users WHERE name = ?", sliced]) # MAPLE_LABEL: SAN_SQL
    safe_sql_like = ActiveRecord::Base.sanitize_sql_like(sliced) # MAPLE_LABEL: SAN_SQL
    safe_sh1 = Shellwords.escape(sliced) # MAPLE_LABEL: SAN_SHELL
    safe_sh2 = Shellwords.shellescape(sliced) # MAPLE_LABEL: SAN_SHELL
    safe_base = File.basename(sliced) # MAPLE_LABEL: SAN_PATH
    safe_cgi_url = CGI.escape(sliced) # MAPLE_LABEL: SAN_URL
    safe_uri_url = URI.encode_www_form_component(sliced) # MAPLE_LABEL: SAN_URL
    safe_int = trimmed.to_i() # MAPLE_LABEL: SAN_STRICT

    # Guard predicates
    if trimmed.match?(/\A[a-z0-9_-]+\z/) # MAPLE_LABEL: GUARD_PRED
      metrics.increment("regex_ok") # MAPLE_LABEL: NONE
    end
    if safe_base.start_with?("doc_") # MAPLE_LABEL: GUARD_PRED
      metrics.increment("prefix_ok") # MAPLE_LABEL: NONE
    end

    # Safe deserialization & XML
    safe_yaml = YAML.safe_load(raw_param) # MAPLE_LABEL: SAFE_DESER_XML
    safe_json = JSON.parse(raw_param) # MAPLE_LABEL: SAFE_DESER_XML

    # Sinks
    sql_text = "SELECT * FROM users WHERE slug = '" + sliced + "'"
    conn.execute(sql_text) # MAPLE_LABEL: SINK_SQLI
    User.find_by_sql(sql_text) # MAPLE_LABEL: SINK_SQLI

    bash_cmd = "sh -c grep " + sliced
    system(bash_cmd) # MAPLE_LABEL: SINK_CMDI
    Open3.capture2(bash_cmd) # MAPLE_LABEL: SINK_CMDI

    html_out = "<div>Welcome " + raw_param + "</div>"
    render(html: html_out) # MAPLE_LABEL: SINK_XSS
    raw_html = raw(html_out) # MAPLE_LABEL: SINK_XSS

    File.read(sliced) # MAPLE_LABEL: SINK_PATH
    send_file(sliced) # MAPLE_LABEL: SINK_PATH

    target_url = "https://" + env_host + "/" + sliced
    parsed_uri = URI.parse(target_url) # MAPLE_LABEL: NONE
    Net::HTTP.get(parsed_uri) # MAPLE_LABEL: SINK_SSRF

    Marshal.load(raw_param) # MAPLE_LABEL: SINK_DESER
    YAML.unsafe_load(raw_param) # MAPLE_LABEL: SINK_DESER
    Nokogiri::XML.parse(raw_param) # MAPLE_LABEL: SINK_XXE
    ldap_conn.search(filter: "(uid=" + sliced + ")") # MAPLE_LABEL: SINK_LDAPI
    xml_doc.xpath("//user[@id='" + sliced + "']") # MAPLE_LABEL: SINK_XPATHI
    eval(raw_param) # MAPLE_LABEL: SINK_CODEI
    redirect_to(target_url) # MAPLE_LABEL: SINK_REDIRECT
    response.set_header("X-Trace-User", raw_header) # MAPLE_LABEL: SINK_HEADER_LOG

    # Benign application calls (NONE)
    tags = [safe_av, safe_erb, safe_h, safe_cgi, safe_frag, safe_loofah]
    tags.push(safe_sql_arr) # MAPLE_LABEL: NONE
    tags.push(safe_sql_like) # MAPLE_LABEL: NONE
    tags.push(safe_sh1) # MAPLE_LABEL: NONE
    tags.push(safe_sh2) # MAPLE_LABEL: NONE
    tags.push(safe_cgi_url) # MAPLE_LABEL: NONE
    tags.push(safe_uri_url) # MAPLE_LABEL: NONE
    payload = JSON.generate(tags) # MAPLE_LABEL: NONE
    now_ts = Time.now() # MAPLE_LABEL: NONE
    metrics.record(payload, now_ts, safe_int, safe_yaml, safe_json, raw_html, raw_cookie, cli_val) # MAPLE_LABEL: NONE
  end
end
