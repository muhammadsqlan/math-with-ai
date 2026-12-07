"""Check every generated page, catalogue row, internal link and file type."""
import argparse
import re
from collections import Counter
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

from catalogue import SITE, load_records


class PageLinks(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids = set()
        self.links = []
        self.rows = []
        self.headings = 0
        self.math = 0

    def handle_starttag(self, tag, attrs):
        values = dict(attrs)
        if "id" in values:
            self.ids.add(values["id"])
        if tag in {"a", "link", "img", "script"}:
            href = values.get("href") or values.get("src")
            if href:
                self.links.append(href)
        if tag == "article" and "result-row" in values.get("class", "").split():
            self.rows.append((values["data-result"], values["data-status"]))
        self.headings += tag == "h1"
        self.math += tag == "math"


def check(output, base_url):
    records = load_records()
    entries = [(r["id"], r["lean_status"]) for r in records]
    prefix = urlsplit(base_url).path.rstrip("/") + "/"
    pages = {}
    assets = {"assets/site.js", "assets/site.css", "assets/reading.css", "assets/favicon.svg",
              "assets/LICENSE.txt", "assets/fonts/NEWSREADER-OFL.txt", "assets/fonts/GEIST-OFL.txt",
              "assets/fonts/newsreader-latin.woff2", "assets/fonts/newsreader-italic-latin.woff2",
              "assets/fonts/geist-latin.woff2", ".nojekyll", "sitemap.xml"}
    for path in output.rglob("*"):
        if not path.is_file():
            continue
        name = path.relative_to(output).as_posix()
        if path.suffix != ".html":
            if name not in assets:
                raise ValueError(f"Unexpected published file: {name}")
            continue
        parser = PageLinks()
        parser.feed(path.read_text(encoding="utf-8"))
        if parser.headings != 1:
            raise ValueError(f"{name}: expected one primary heading")
        pages[name] = parser
    if pages["index.html"].rows != entries:
        raise ValueError("Search rows or formalization statuses differ from catalog.json")
    for identifier, _ in entries:
        for name in [f"results/{identifier}/index.html", f"results/{identifier}/proof/index.html"]:
            if name not in pages:
                raise ValueError("Missing page: " + name)
    if not all((output / name).is_file() for name in assets):
        raise ValueError("A site asset is missing")
    for css in (output / "assets").glob("*.css"):
        for url in re.findall(r"""url\(["']?([^)'"]+)["']?\)""", css.read_text(encoding="utf-8")):
            if not url.startswith("data:") and not (css.parent / url).is_file():
                raise ValueError(f"{css.name}: missing stylesheet resource {url}")

    errors = []
    for name, page in pages.items():
        for href in page.links:
            parsed = urlsplit(href)
            if parsed.netloc or parsed.scheme:
                continue
            if parsed.path:
                if not parsed.path.startswith(prefix):
                    errors.append(f"{name}: link outside the project: {href}")
                    continue
                target = unquote(parsed.path[len(prefix):])
                if not target or target.endswith("/"):
                    target += "index.html"
            else:
                target = name
            if target not in pages and target not in assets:
                errors.append(f"{name}: missing {href}")
            elif parsed.fragment and target in pages and unquote(parsed.fragment) not in pages[target].ids:
                errors.append(f"{name}: missing anchor {href}")
    if errors:
        raise ValueError("\n".join(errors))
    if not any(p.math for p in pages.values()):
        raise ValueError("No rendered MathML found")
    print(f"{len(pages)} pages, {len(entries)} results, all local links and publication assets passed.")
    print(dict(Counter(status for _, status in entries)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--base-url", default=SITE)
    args = parser.parse_args()
    check(args.output, args.base_url)
