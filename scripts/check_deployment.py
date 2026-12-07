"""Exercise the public Pages release from GitHub's runner after deployment."""
import argparse
import shutil
import subprocess
import time
from html.parser import HTMLParser
from urllib.error import URLError
from urllib.request import urlopen

from catalogue import REPO, SITE, load_records


class VisibleRows(HTMLParser):
    def __init__(self):
        super().__init__()
        self.visible = []

    def handle_starttag(self, tag, attrs):
        row = dict(attrs)
        if tag == "article" and "data-result" in row and "hidden" not in row:
            self.visible.append(row["data-result"])


def get(url):
    with urlopen(url, timeout=15) as response:
        return response.read()


def check(revision):
    commit = f"{REPO}/commit/{revision}".encode()
    for attempt in range(24):
        try:
            html = get(SITE + "?revision=" + revision + "&attempt=" + str(attempt))
            if commit in html:
                break
        except (OSError, URLError) as error:
            print(f"Waiting for Pages: {error}", flush=True)
        time.sleep(5)
    else:
        raise RuntimeError("The CDN did not serve the deployed source revision")
    entries = load_records()
    rows = VisibleRows()
    rows.feed(html.decode())
    assert rows.visible == [r["id"] for r in entries], "Incomplete server-rendered catalogue"
    for route in ("results/1499/", "results/1499/proof/", "docs/lean-status/", "history/"):
        assert commit in get(SITE + route + "?revision=" + revision), route
    for font in ("geist-latin", "newsreader-latin", "newsreader-italic-latin"):
        assert get(SITE + "assets/fonts/" + font + ".woff2").startswith(b"wOF2"), font

    chrome = shutil.which("google-chrome") or shutil.which("chromium")
    if not chrome:
        raise RuntimeError("Chrome is required for the live filter check")
    for viewport in ("1440,900", "390,844"):
        result = subprocess.run([chrome, "--headless", "--no-sandbox", "--disable-dev-shm-usage",
                                 "--window-size=" + viewport, "--virtual-time-budget=5000", "--dump-dom",
                                 SITE + "?q=A279405&category=graphs&lean=partial&revision=" + revision],
                                capture_output=True, text=True, check=True, timeout=55)
        filtered = VisibleRows()
        filtered.feed(result.stdout)
        assert filtered.visible == ["1499"], f"{viewport}: search and filters did not select record 1499"
    print(f"Public commit {revision[:7]} served {len(entries)} records. Desktop and mobile search passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("revision")
    check(parser.parse_args().revision)
