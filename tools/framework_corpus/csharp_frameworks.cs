// Multi-framework C# security API corpus: ASP.NET Core, Entity Framework Core, Dapper,
// System.Text.Encodings.Web, WebUtility, HttpUtility, Ganss.Xss.HtmlSanitizer, SqlParameter,
// BinaryFormatter, XmlDocument.

using System;
using System.Collections.Generic;
using System.Data.SqlClient;
using System.Diagnostics;
using System.IO;
using System.Net;
using System.Net.Http;
using System.Runtime.Serialization.Formatters.Binary;
using System.Text.Encodings.Web;
using System.Text.Json;
using System.Text.RegularExpressions;
using System.Web;
using System.Xml;

namespace Corpus.Security
{
    public class FrameworkCorpusController
    {
        public void HandleAspNetAndData(
            HttpRequest request,
            HttpResponse response,
            SqlConnection sqlConn,
            DbContext efContext,
            HttpClient httpClient,
            HtmlSanitizer ganssSanitizer,
            DirectorySearcher ldapSearcher,
            XmlDocument xmlDoc,
            BinaryFormatter binFormatter,
            ScriptHost scriptHost,
            MetricsClient metrics)
        {
            // Sources
            string rawQuery = request.Query.GetValue("q"); // MAPLE_LABEL: SOURCE_HTTP
            string rawHeader = request.Headers.GetValue("X-User-Id"); // MAPLE_LABEL: SOURCE_HTTP
            string rawCookie = request.Cookies.GetValue("sid"); // MAPLE_LABEL: SOURCE_HTTP
            string envHost = Environment.GetEnvironmentVariable("API_HOST"); // MAPLE_LABEL: SOURCE_ENV_FILE

            // Propagators
            string trimmed = rawQuery.Trim(); // MAPLE_LABEL: PROPAGATOR
            string lowered = trimmed.ToLowerInvariant(); // MAPLE_LABEL: PROPAGATOR
            string replaced = lowered.Replace(" ", "_"); // MAPLE_LABEL: PROPAGATOR
            string subVal = replaced.Substring(0, 32); // MAPLE_LABEL: PROPAGATOR

            // HTML Sanitizers (System.Text.Encodings.Web, WebUtility, HttpUtility, Ganss.Xss)
            string encHtml = HtmlEncoder.Default.Encode(rawQuery); // MAPLE_LABEL: SAN_HTML
            string encJs = JavaScriptEncoder.Default.Encode(rawQuery); // MAPLE_LABEL: SAN_HTML
            string webHtml = WebUtility.HtmlEncode(rawQuery); // MAPLE_LABEL: SAN_HTML
            string httpHtml = HttpUtility.HtmlEncode(rawQuery); // MAPLE_LABEL: SAN_HTML
            string ganssClean = ganssSanitizer.Sanitize(rawQuery); // MAPLE_LABEL: SAN_HTML

            // URL / Path / SQL / Shell / Strict sanitizers
            string encUrl = UrlEncoder.Default.Encode(subVal); // MAPLE_LABEL: SAN_URL
            string httpUrl = HttpUtility.UrlEncode(subVal); // MAPLE_LABEL: SAN_URL
            string safeFile = Path.GetFileName(subVal); // MAPLE_LABEL: SAN_PATH
            SqlCommand sqlCmd = sqlConn.CreateCommand(); // MAPLE_LABEL: NONE
            sqlCmd.Parameters.AddWithValue("@slug", subVal); // MAPLE_LABEL: SAN_SQL
            SqlParameter sqlParam = new SqlParameter("@slug", subVal);
            int parsedInt = 0;
            if (int.TryParse(trimmed, out parsedInt)) // MAPLE_LABEL: GUARD_PRED
            {
                metrics.Increment("valid_int"); // MAPLE_LABEL: NONE
            }
            Guid parsedGuid = Guid.Empty;
            if (Guid.TryParse(trimmed, out parsedGuid)) // MAPLE_LABEL: GUARD_PRED
            {
                metrics.Increment("valid_guid"); // MAPLE_LABEL: NONE
            }
            if (Regex.IsMatch(trimmed, "^[a-z0-9_-]+$")) // MAPLE_LABEL: GUARD_PRED
            {
                metrics.Increment("valid_regex"); // MAPLE_LABEL: NONE
            }
            int strictInt = int.Parse(trimmed); // MAPLE_LABEL: SAN_STRICT
            Guid strictGuid = Guid.Parse(trimmed); // MAPLE_LABEL: SAN_STRICT

            // Safe deserialization & XML
            var safeJson = JsonSerializer.Deserialize(rawQuery, typeof(UserRecord)); // MAPLE_LABEL: SAFE_DESER_XML

            // Sinks
            string sqlText = "SELECT * FROM Users WHERE Slug = '" + subVal + "'";
            sqlConn.Query(sqlText); // MAPLE_LABEL: SINK_SQLI
            efContext.Database.ExecuteSqlRaw(sqlText); // MAPLE_LABEL: SINK_SQLI

            string shellCmd = "sh -c grep " + subVal;
            Process.Start("sh", shellCmd); // MAPLE_LABEL: SINK_CMDI

            string htmlBody = "<div>Welcome " + rawQuery + "</div>";
            response.WriteAsync(htmlBody); // MAPLE_LABEL: SINK_XSS

            File.ReadAllText(subVal); // MAPLE_LABEL: SINK_PATH
            File.Delete(subVal); // MAPLE_LABEL: SINK_PATH

            string targetUrl = "https://" + envHost + "/" + subVal;
            httpClient.GetStringAsync(targetUrl); // MAPLE_LABEL: SINK_SSRF

            MemoryStream memStream = new MemoryStream();
            binFormatter.Deserialize(memStream); // MAPLE_LABEL: SINK_DESER
            xmlDoc.LoadXml(rawQuery); // MAPLE_LABEL: SINK_XXE
            ldapSearcher.FindAll("(uid=" + subVal + ")"); // MAPLE_LABEL: SINK_LDAPI
            xmlDoc.SelectNodes("//user[@id='" + subVal + "']"); // MAPLE_LABEL: SINK_XPATHI
            scriptHost.Evaluate(rawQuery); // MAPLE_LABEL: SINK_CODEI
            response.Redirect(targetUrl); // MAPLE_LABEL: SINK_REDIRECT
            response.Headers.Append("X-User-Tag", rawHeader); // MAPLE_LABEL: SINK_HEADER_LOG

            // Benign application calls (NONE)
            List<string> items = new List<string>();
            items.Add(encHtml); // MAPLE_LABEL: NONE
            items.Add(encJs); // MAPLE_LABEL: NONE
            items.Add(webHtml); // MAPLE_LABEL: NONE
            items.Add(httpHtml); // MAPLE_LABEL: NONE
            items.Add(ganssClean); // MAPLE_LABEL: NONE
            items.Add(encUrl); // MAPLE_LABEL: NONE
            items.Add(httpUrl); // MAPLE_LABEL: NONE
            items.Add(safeFile); // MAPLE_LABEL: NONE
            string outJson = JsonSerializer.Serialize(items); // MAPLE_LABEL: NONE
            metrics.Record(outJson, sqlParam, parsedInt, parsedGuid, strictInt, strictGuid, safeJson, rawCookie); // MAPLE_LABEL: NONE
        }
    }
}
