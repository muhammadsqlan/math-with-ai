"""Render the public research catalogue and its source notes as static HTML."""
import argparse
import json
import os
import posixpath
import re
import shutil
import subprocess
import xml.etree.ElementTree as ET
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from html import escape
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit

from catalogue import INTRO, LABEL, NAME, REPO, ROOT, SITE, check_indexes, load_records


READER = ("markdown+gfm_auto_identifiers+autolink_bare_uris+tex_math_single_backslash"
          "+tex_math_dollars+task_lists-raw_html-raw_attribute-smart")
DOCS = {"CONTENTS.md": ("catalogue/", "Full catalogue"),
        "docs/verification.md": ("docs/verification/", "Verification"),
        "docs/lean-status.md": ("docs/lean-status/", "Lean status"),
        "HISTORY.md": ("history/", "History")}


def slug(text):
    return re.sub(r"[^a-z0-9]+", "-", text.lower()).strip("-")


def reading_label(record):
    return {"Written notes": "Proof notes", "Audit": "Audit",
            "Exposition": "Exposition"}[record["evidence"]]


def link(href, text):
    return f'<a href="{escape(href)}">{escape(text)}</a>'


def github(path):
    kind = "tree" if (ROOT / path).is_dir() else "blob"
    return f"{REPO}/{kind}/main/{quote(path)}"


def plain(node):
    """Plain text from Pandoc inlines for headings and the search index."""
    if isinstance(node, list):
        return "".join(plain(item) for item in node)
    if not isinstance(node, dict):
        return ""
    kind, value = node.get("t"), node.get("c")
    if kind in ("Space", "SoftBreak", "LineBreak"):
        return " "
    if kind == "Str":
        return value
    if kind in ("Code", "Math"):
        return value[-1]
    if kind in ("Link", "Image", "Span"):
        return plain(value[1])
    if kind == "Header":
        return plain(value[2])
    return plain(value)


@dataclass
class Page:
    source: str
    route: str
    title: str
    record: dict | None = None
    reading: bool = False


class CatalogueSite:
    def __init__(self, output, base_url, pandoc):
        self.output = output
        self.base_url = base_url.rstrip("/") + "/"
        self.prefix = urlsplit(self.base_url).path
        self.pandoc = pandoc
        self.records = load_records()
        check_indexes(self.records)
        self.revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        self.pages = [Page(source, route, title) for source, (route, title) in DOCS.items()]
        for r in self.records:
            route = f"results/{r['id']}/"
            self.pages += [Page(r["path"], route, r["title"], r),
                           Page(r["reading"], route + "proof/", reading_label(r), r, True)]
        self.routes = {"README.md": "", **{p.source: p.route for p in self.pages}}
        # Shared November reports have a separate reading context for each result.
        shared = Counter(p.source for p in self.pages)
        for source, occurrences in shared.items():
            if occurrences > 1:
                self.routes.pop(source)

    def url(self, route=""):
        return self.prefix + route

    def target(self, href, page):
        parsed = urlsplit(href)
        if parsed.scheme in ("https", "http", "mailto") or href.startswith("#"):
            return href
        if parsed.scheme or parsed.netloc or not parsed.path:
            return None
        path = unquote(parsed.path)
        target = posixpath.normpath(posixpath.join(posixpath.dirname(page.source), path))
        if target.startswith(("/", "../")):
            return None
        local = ROOT / target
        if not local.exists() and (ROOT / path).is_file():
            target, local = path, ROOT / path
        if local.is_dir() and (local / "README.md").is_file():
            target += "/README.md"
        if page.record and target == page.record["reading"]:
            resolved = self.url(f"results/{page.record['id']}/proof/")
        elif target in self.routes:
            resolved = self.url(self.routes[target])
        elif (ROOT / target).exists():
            resolved = github(target)
        else:
            return None
        return resolved + ("?" + parsed.query if parsed.query else "") + ("#" + parsed.fragment if parsed.fragment else "")

    def render(self, page):
        def convert(args, data):
            cmd = [self.pandoc, *args]
            run = subprocess.run(cmd, input=data, capture_output=True)
            if run.returncode:
                raise RuntimeError(f"{page.source}: {run.stderr.decode(errors='replace')}")
            return run.stdout

        document = json.loads(convert(["--from", READER, "--to", "json"], (ROOT / page.source).read_bytes()))
        blocks = document["blocks"]
        if blocks and blocks[0]["t"] == "Header" and blocks[0]["c"][0] == 1:
            heading = plain(blocks[0])
            blocks.pop(0)
        else:
            heading = ""
        toc = []
        def walk(node):
            if isinstance(node, list):
                for item in node:
                    walk(item)
            if not isinstance(node, dict):
                return
            kind, value = node.get("t"), node.get("c")
            if kind == "Header":
                value[0] = max(2, value[0])
                if value[0] <= 3:
                    toc.append((value[0], value[1][0], plain(value[2])))
            elif kind in ("Link", "Image"):
                resolved = self.target(value[2][0], page)
                if resolved and (kind != "Image" or resolved.startswith(self.prefix)):
                    value[2][0] = resolved
                else:
                    node["t"], node["c"] = "Span", [value[0], value[1]]
            walk(node.get("c"))
        walk(blocks)
        search = " ".join(plain(b) for b in blocks if b["t"] in {"Para", "Plain", "Header"})
        body = convert(["--from", "json", "--to", "html5", "--mathml", "--wrap=none"],
                       json.dumps(document).encode()).decode()
        return self.detail(page, heading, body, toc), " ".join(search.split())[:30000]

    def status(self, record):
        status = record["lean_status"]
        return f'<span class="status" data-status="{status}">Lean: {LABEL[status].lower()}</span>'

    def shell(self, route, title, description, content, source, *, home=False):
        canonical, favicon = self.base_url + route, self.url("assets/favicon.svg")
        nav = '<a class="portfolio-home" href="https://github.com/muhammadsqlan">Home</a>'
        nav += "".join(link(target, name) for target, name in [
            (self.url(), "Results"), (self.url("docs/verification/"), "Verification"),
            (self.url("docs/lean-status/"), "Lean status"), (REPO, "GitHub")])
        foot = "".join([link(github(source), "View source"), link(self.url("catalogue/#primary-sources"), "Primary sources"),
                        link(self.url("history/"), "History"), link(f"{REPO}/commit/{self.revision}", "Source " + self.revision[:7])])
        schema = {"@context": "https://schema.org", "@type": "CollectionPage" if home else "WebPage",
                  "name": title, "url": canonical, "description": description}
        schema_json = json.dumps(schema, ensure_ascii=False).replace("<", "\\u003c")
        return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="color-scheme" content="light"><meta name="theme-color" content="#f7f9f8">
<title>{escape(title)}</title><meta name="description" content="{escape(description)}">
<link rel="canonical" href="{escape(canonical)}"><meta property="og:site_name" content="{NAME}">
<meta property="og:type" content="{'website' if home else 'article'}"><meta property="og:title" content="{escape(title)}">
<meta property="og:url" content="{escape(canonical)}"><meta property="og:description" content="{escape(description)}">
<meta name="twitter:card" content="summary"><link rel="icon" type="image/svg+xml" href="{favicon}">
<link rel="stylesheet" href="{self.url('assets/site.css')}"><link rel="stylesheet" href="{self.url('assets/reading.css')}">
<script defer src="{self.url('assets/site.js')}"></script>
<script type="application/ld+json">{schema_json}</script></head>
<body class="{'index-page' if home else 'detail-page'}"><a class="skip-link" href="#main">Skip to content</a>
<header class="site-header"><div class="container header-inner"><a class="brand" href="{self.url()}"><img src="{favicon}" alt="" width="28" height="28"><span>{NAME}</span></a>
<nav class="site-nav" aria-label="Main navigation">{nav}</nav></div></header>
<main id="main" class="container">{content}</main>
<footer class="site-footer"><div class="container footer-inner"><p>Maintained by {link("https://github.com/muhammadsqlan", "@muhammadsqlan")}. {link(github("site/README.md"), "Design credits")}.</p>
<nav aria-label="Footer navigation">{foot}</nav></div></footer></body></html>
'''

    def detail(self, page, heading, body, toc):
        r = page.record
        nav, status = "", ""
        crumbs = link(self.url(), "All results") + '<span aria-hidden="true">/</span>'
        title = page.title
        if r:
            result = self.url(f"results/{r['id']}/")
            crumbs += link(result, r["title"])
            title = (heading or reading_label(r)) if page.reading else r["title"]
            status = f'<p class="article-meta">{self.status(r)}{link(self.url("docs/lean-status/"), "Exact checked scope")}</p>'
            if "lean_scope" in r:
                status += f'<details class="scope-details"><summary>What Lean checks</summary><p>{escape(r["lean_scope"])} {link(github(r["lean_evidence"]), "Lean source")}</p></details>'
            if "lean_archive_note" in r:
                status += f'<details class="scope-details"><summary>Archive record</summary><p>{escape(r["lean_archive_note"])}</p></details>'
            navlinks = [(result, "Result overview"), (result + "proof/", reading_label(r))]
            if "lean_evidence" in r:
                navlinks.append((github(r["lean_evidence"]), "Lean source"))
            items = "".join(f'<li>{link(href, label)}</li>' for href, label in navlinks)
            nav = f'<nav class="article-nav" aria-label="Result pages"><h2>Result</h2><ul>{items}</ul></nav>'
        else:
            crumbs += f'<span>{escape(title)}</span>'
        if toc:
            items = "".join(f'<li class="toc-level-{level}">{link("#" + anchor, label)}</li>' for level, anchor, label in toc)
            nav += f'<nav class="page-toc" aria-label="On this page"><h2>On this page</h2><ul>{items}</ul></nav>'
        content = f'''<nav class="breadcrumbs" aria-label="Breadcrumb">{crumbs}</nav>
<header class="article-header"><h1 id="page-title">{escape(title)}</h1>{status}</header>
<div class="article-layout"><aside class="article-sidebar">{nav}</aside><article class="prose">{body}</article></div>'''
        return self.shell(page.route, (r["title"] + " · " + page.title if r and page.reading else title) + " | " + NAME,
                          r["summary"] if r else page.title + " for the Math with AI research collection.", content, page.source)

    def home(self, search):
        rows = []
        for r in self.records:
            route, subject = self.url(f"results/{r['id']}/"), slug(r["topic"])
            side = link(route, "Read result") + link(route + "proof/", reading_label(r))
            text = " ".join([r["id"], r["title"], r["summary"], r["topic"], r.get("lean_scope", ""), search[r["id"]]])
            rows.append(f'''<article class="result-row" data-result="{r["id"]}" data-category="{subject}" data-status="{r["lean_status"]}" data-search="{escape(text)}">
<div class="result-main"><div class="result-meta"><span>{escape(r["topic"])}</span></div>
<h2 class="result-title">{link(route, r["title"])}</h2><div class="result-summary"><p>{escape(r["summary"])}</p></div></div>
<div class="result-side">{self.status(r)}<div class="result-links">{side}</div></div></article>''')
        options = "".join(f'<option value="{slug(s)}">{escape(s)}</option>' for s in sorted({r["topic"] for r in self.records}))
        statuses = "".join(f'<option value="{key}">{label}</option>' for key, label in LABEL.items())
        counts, total = Counter(r["lean_status"] for r in self.records), len(rows)
        content = f'''<section class="intro" aria-labelledby="collection-title"><h1 id="collection-title" class="intro-title">{NAME}</h1>
<p class="intro-description">{INTRO}</p><p class="intro-meta">{total} research entries · {counts["full"]} stated results formalized in Lean · {counts["partial"]} partial formalizations · {counts["none"]} without a public Lean proof</p></section>
<section class="catalogue" aria-label="Research catalogue"><form class="catalogue-tools" role="search" method="get" action="{self.url()}">
<div class="search-field"><label for="search">Search results</label><input type="search" id="search" name="q" placeholder="Problem, author, or OEIS number" autocomplete="off" aria-controls="result-list"></div>
<div class="filter-field"><label for="category">Subject</label><select id="category" name="category"><option value="">All subjects</option>{options}</select></div>
<div class="filter-field"><label for="lean-status">Lean status</label><select id="lean-status" name="lean"><option value="">All statuses</option>{statuses}</select></div>
<button id="clear-filters" class="clear-filters" type="button">Clear filters</button></form>
<noscript><style>.catalogue-tools{{display:none}}</style></noscript>
<div class="catalogue-summary"><p id="results-count" aria-live="polite">{total} results</p>{link(self.url("catalogue/"), "Full catalogue and sources")}</div>
<div id="result-list" class="result-list">{"".join(rows)}</div><div id="empty-state" class="empty-state" hidden><h2>No matching results</h2><p>Try a shorter search or clear the filters.</p></div></section>
<aside class="collection-note"><p>Lean status describes the statement on each result page. {link(self.url("docs/lean-status/"), "Read the exact scope and evidence.")}</p></aside>'''
        return self.shell("", NAME + " | Proofs, counterexamples and Lean formalizations", INTRO, content, "README.md", home=True)

    def save(self, route, content):
        dest = self.output / route / "index.html"
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("x", encoding="utf-8") as f:
            f.write(content)

    def build(self):
        self.output.mkdir(exist_ok=True, parents=True)
        if any(self.output.iterdir()):
            raise ValueError(f"Choose an empty build directory: {self.output}")
        with ThreadPoolExecutor(max_workers=min(6, os.cpu_count() or 1)) as pool:
            rendered = pool.map(self.render, self.pages)
            search = {r["id"]: "" for r in self.records}
            for page, (html, words) in zip(self.pages, rendered):
                self.save(page.route, html)
                if page.record:
                    search[page.record["id"]] += " " + words
        self.save("", self.home(search))
        assets = self.output / "assets"
        assets.mkdir()
        for name in ("site.css", "reading.css", "site.js", "favicon.svg"):
            shutil.copyfile(ROOT / "site" / "assets" / name, assets / name)
        shutil.copytree(ROOT / "site/assets/fonts", assets / "fonts")
        shutil.copyfile(ROOT / "site/LICENSE", assets / "LICENSE.txt")
        (self.output / ".nojekyll").touch()
        content = f'<section class="intro error-page"><h1>Page not found</h1><p>{link(self.url(), "Browse and search the catalogue")}</p></section>'
        (self.output / "404.html").write_text(self.shell("404.html", "Page not found | " + NAME, INTRO, content, "README.md"), encoding="utf-8")
        sitemap = ET.Element("urlset", xmlns="http://www.sitemaps.org/schemas/sitemap/0.9")
        for route in [""] + [p.route for p in self.pages]:
            ET.SubElement(ET.SubElement(sitemap, "url"), "loc").text = self.base_url + route
        ET.ElementTree(sitemap).write(self.output / "sitemap.xml", encoding="utf-8", xml_declaration=True)
        print(f"Built {len(self.records)} records and {len(self.pages) + 2} HTML pages.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--base-url", default=SITE)
    parser.add_argument("--pandoc", default="pandoc")
    args = parser.parse_args()
    CatalogueSite(args.output.resolve(), args.base_url, args.pandoc).build()
