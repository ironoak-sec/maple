"""Multi-framework Python security API corpus: Flask, FastAPI, Django, SQLAlchemy, Jinja2, MarkupSafe, Bleach, nh3, Werkzeug, Pydantic, psycopg2, defusedxml."""

import html
import json
import logging
import os
import pickle
import re
import shlex
import sqlite3
import subprocess
import urllib.parse
import urllib.request
import uuid
import xml.etree.ElementTree as ET
import yaml
import bleach
import defusedxml.ElementTree as DefusedET
import markupsafe
import nh3
import psycopg2
from psycopg2 import sql
import requests
from flask import Flask, make_response, redirect, render_template_string, request, send_file
from fastapi import FastAPI, Request
from django.http import HttpResponse, HttpResponseRedirect
from django.utils.html import escape as django_escape, format_html
from sqlalchemy import text
from werkzeug.utils import safe_join, secure_filename
from pydantic import BaseModel

app = Flask(__name__)
api = FastAPI()
logger = logging.getLogger("app.security")


class ProfileInput(BaseModel):
    username: str
    bio: str


def flask_sources_and_sanitizers(db_conn: sqlite3.Connection, ldap_conn, xml_doc):
    # Sources
    user_q = request.args.get("q")  # MAPLE_LABEL: SOURCE_HTTP
    body_name = request.form.get("name")  # MAPLE_LABEL: SOURCE_HTTP
    auth_hdr = request.headers.get("X-User")  # MAPLE_LABEL: SOURCE_HTTP
    session_tok = request.cookies.get("sid")  # MAPLE_LABEL: SOURCE_HTTP
    payload = request.get_json()  # MAPLE_LABEL: SOURCE_HTTP
    api_secret = os.environ.get("APP_MODE")  # MAPLE_LABEL: SOURCE_ENV_FILE
    env_host = os.getenv("BACKEND_HOST")  # MAPLE_LABEL: SOURCE_ENV_FILE
    raw_line = input("Enter record id: ")  # MAPLE_LABEL: SOURCE_ENV_FILE

    # Propagators
    trimmed = user_q.strip()  # MAPLE_LABEL: PROPAGATOR
    lowered = trimmed.lower()  # MAPLE_LABEL: PROPAGATOR
    joined = ",".join([lowered, body_name])  # MAPLE_LABEL: PROPAGATOR
    replaced = joined.replace(";", "_")  # MAPLE_LABEL: PROPAGATOR

    # HTML Sanitizers (MarkupSafe, Bleach, nh3, Django, stdlib)
    safe_ms = markupsafe.escape(body_name)  # MAPLE_LABEL: SAN_HTML
    safe_bleach = bleach.clean(body_name)  # MAPLE_LABEL: SAN_HTML
    safe_links = bleach.linkify(body_name)  # MAPLE_LABEL: SAN_HTML
    safe_nh3 = nh3.clean(body_name)  # MAPLE_LABEL: SAN_HTML
    safe_dj = django_escape(body_name)  # MAPLE_LABEL: SAN_HTML
    safe_fmt = format_html("<p>{}</p>", body_name)  # MAPLE_LABEL: SAN_HTML
    safe_std = html.escape(body_name)  # MAPLE_LABEL: SAN_HTML

    # SQL / Shell / Path / URL / Strict sanitizers
    safe_ident = sql.Identifier(lowered)  # MAPLE_LABEL: SAN_SQL
    safe_lit = sql.Literal(lowered)  # MAPLE_LABEL: SAN_SQL
    safe_cmd = shlex.quote(lowered)  # MAPLE_LABEL: SAN_SHELL
    safe_fname = secure_filename(user_q)  # MAPLE_LABEL: SAN_PATH
    safe_path = safe_join("/var/uploads", user_q)  # MAPLE_LABEL: SAN_PATH
    safe_base = os.path.basename(user_q)  # MAPLE_LABEL: SAN_PATH
    safe_url = urllib.parse.quote(user_q)  # MAPLE_LABEL: SAN_URL
    safe_qplus = urllib.parse.quote_plus(user_q)  # MAPLE_LABEL: SAN_URL
    safe_int = int(user_q)  # MAPLE_LABEL: SAN_STRICT
    safe_uid = uuid.UUID(session_tok)  # MAPLE_LABEL: SAN_STRICT

    # Guard predicates
    if user_q.isdigit():  # MAPLE_LABEL: GUARD_PRED
        valid_num = safe_int
    if lowered.isalnum():  # MAPLE_LABEL: GUARD_PRED
        valid_slug = lowered
    if re.fullmatch(r"^[a-z0-9_-]+$", lowered):  # MAPLE_LABEL: GUARD_PRED
        valid_match = lowered

    # Safe deserialization and XML parsing
    safe_xml = DefusedET.fromstring(body_name)  # MAPLE_LABEL: SAFE_DESER_XML
    safe_cfg = yaml.safe_load(body_name)  # MAPLE_LABEL: SAFE_DESER_XML
    safe_obj = json.loads(body_name)  # MAPLE_LABEL: SAFE_DESER_XML
    profile = ProfileInput.model_validate(payload)  # MAPLE_LABEL: SAFE_DESER_XML

    # Sinks
    cursor = db_conn.cursor()  # MAPLE_LABEL: NONE
    sql_str = "SELECT * FROM users WHERE name = '" + lowered + "'"
    db_rows = cursor.execute(sql_str)  # MAPLE_LABEL: SINK_SQLI
    shell_cmd = "sh -c grep " + lowered
    cmd_rc = os.system(shell_cmd)  # MAPLE_LABEL: SINK_CMDI
    cmd_proc = subprocess.Popen(shell_cmd, shell=True)  # MAPLE_LABEL: SINK_CMDI
    html_tpl = "<div>Welcome " + body_name + "</div>"
    rendered = render_template_string(html_tpl)  # MAPLE_LABEL: SINK_XSS
    resp = HttpResponse(html_tpl)  # MAPLE_LABEL: SINK_XSS
    file_resp = send_file(user_q)  # MAPLE_LABEL: SINK_PATH
    fh = open(user_q, "r")  # MAPLE_LABEL: SINK_PATH
    target_url = "https://" + env_host + "/" + lowered
    ext_resp = requests.get(target_url)  # MAPLE_LABEL: SINK_SSRF
    raw_resp = urllib.request.urlopen(target_url)  # MAPLE_LABEL: SINK_SSRF
    loaded_pickle = pickle.loads(body_name)  # MAPLE_LABEL: SINK_DESER
    loaded_yaml = yaml.unsafe_load(body_name)  # MAPLE_LABEL: SINK_DESER
    parsed_xml = ET.fromstring(body_name)  # MAPLE_LABEL: SINK_XXE
    ldap_rows = ldap_conn.search_s("dc=example,dc=com", 2, "(uid=" + lowered + ")")  # MAPLE_LABEL: SINK_LDAPI
    xpath_nodes = xml_doc.xpath("//user[@name='" + lowered + "']")  # MAPLE_LABEL: SINK_XPATHI
    eval_res = eval(body_name)  # MAPLE_LABEL: SINK_CODEI
    exec_res = exec(body_name)  # MAPLE_LABEL: SINK_CODEI
    redir = redirect(target_url)  # MAPLE_LABEL: SINK_REDIRECT
    dj_redir = HttpResponseRedirect(target_url)  # MAPLE_LABEL: SINK_REDIRECT
    flask_resp = make_response("ok")  # MAPLE_LABEL: NONE
    hdr_res = flask_resp.headers.add("X-Trace", auth_hdr)  # MAPLE_LABEL: SINK_HEADER_LOG
    log_res = logger.info("Request trace: %s", auth_hdr)  # MAPLE_LABEL: SINK_HEADER_LOG

    return (
        safe_ms, safe_bleach, safe_links, safe_nh3, safe_dj, safe_fmt, safe_std,
        safe_ident, safe_lit, safe_cmd, safe_fname, safe_path, safe_base,
        safe_url, safe_qplus, safe_uid, safe_xml, safe_cfg, safe_obj, profile,
        rendered, resp, file_resp, fh, ext_resp, raw_resp, loaded_pickle,
        loaded_yaml, parsed_xml, eval_res, exec_res, redir, dj_redir, raw_line,
        api_secret, replaced, valid_num, valid_slug, valid_match, db_rows,
        cmd_rc, cmd_proc, ldap_rows, xpath_nodes, hdr_res, log_res,
    )


def fastapi_and_sqlalchemy_flow(req: Request, sa_session, metrics_client):
    # FastAPI sources
    q_param = req.query_params.get("filter")  # MAPLE_LABEL: SOURCE_HTTP
    hdr_val = req.headers.get("X-Tenant")  # MAPLE_LABEL: SOURCE_HTTP

    # SQLAlchemy raw query sink
    raw_stmt = text("SELECT id, email FROM accounts WHERE tenant = '" + q_param + "'")  # MAPLE_LABEL: SINK_SQLI
    sa_rows = sa_session.execute(raw_stmt)  # MAPLE_LABEL: SINK_SQLI

    # Realistic benign business logic calls (NONE)
    items = [1, 2, 3]
    appended = items.append(4)  # MAPLE_LABEL: NONE
    sorted_items = sorted(items)  # MAPLE_LABEL: NONE
    count = len(sorted_items)  # MAPLE_LABEL: NONE
    summary = {"tenant": hdr_val, "count": count}
    serialized = json.dumps(summary)  # MAPLE_LABEL: NONE
    inc_res = metrics_client.increment("requests.processed")  # MAPLE_LABEL: NONE
    gauge_res = metrics_client.gauge("queue.depth", count)  # MAPLE_LABEL: NONE
    cache_key = summary.get("tenant")  # MAPLE_LABEL: NONE
    elapsed = round(1.2345, 2)  # MAPLE_LABEL: NONE
    return serialized, cache_key, elapsed, sa_rows, appended, inc_res, gauge_res
