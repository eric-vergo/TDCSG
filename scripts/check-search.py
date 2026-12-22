# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude Opus 5.5
"""Check in Chromium and in WebKit, the engine of Safari, that the search of the rendered
blueprint is usable.

    python3 -I scripts/check-search.py SITE QUERY

SITE is the generator's `html-multi` folder and QUERY a text that has a result. The site is served
below a folder, as on GitHub Pages. On the front page the query is typed in the search box and the
first result opened with the keyboard: its page must load and have the place that the link names,
and the search box of that page must find results too. At each width of `WIDTHS` the list of
results must lie inside the window. A script error of a page fails the check. It needs Playwright
for Python with its Chromium and WebKit. Exit status 0 when the search is usable in both engines, 1
otherwise.
"""
import functools
import http.server
import sys
import threading
from pathlib import Path

from playwright.sync_api import Error, sync_playwright

ENGINES = ("chromium", "webkit")
# The widths of the window (px) at which the place of the result list is checked.
WIDTHS = (1440, 900, 390)


class Handler(http.server.SimpleHTTPRequestHandler):
    """The site's files at `/site/`."""

    def translate_path(self, path):
        return super().translate_path(path[len("/site"):] if path.startswith("/site/") else "/-")

    def log_message(self, *args):
        pass


def find(page, query):
    """Type `query` in the search box of the open page and wait for a result."""
    page.get_by_role("searchbox").click()
    page.keyboard.type(query, delay=30)
    page.locator("a.search-result-link").first.wait_for()


def open_first(page):
    """Open the first result with the keyboard; its page must have the place the link names."""
    page.keyboard.press("ArrowDown")
    target = page.locator("[role=option][aria-selected=true] a.search-result-link").get_attribute(
        "href", timeout=2000)
    with page.expect_navigation() as opened:
        page.keyboard.press("Enter")
    if opened.value is not None and not opened.value.ok:
        raise Error(f"{page.url}: status {opened.value.status}")
    if not page.evaluate("""() => !location.hash ||
        !!document.getElementById(decodeURIComponent(location.hash.slice(1)))"""):
        raise Error(f"{page.url}: no such place (the result's link is {target})")


def list_inside(page):
    """The list of results lies inside the window, from side to side and from its top."""
    left, top, right, width = page.get_by_role("listbox", name="Results").evaluate("""e => {
      const r = e.getBoundingClientRect();
      return [r.left, r.top, r.right, document.documentElement.clientWidth]; }""")
    if left < 0 or top < 0 or right > width:
        raise Error(f"the result list spans {left:.0f} to {right:.0f} px in a window of {width} px")


def check(browser, base, query):
    """Why the search is not usable in `browser`, `None` when it is."""
    page = browser.new_page()
    page.set_default_timeout(10000)
    errors = []
    page.on("pageerror", lambda e: errors.append(str(e)))
    try:
        for width in WIDTHS:
            page.set_viewport_size({"width": width, "height": 850})
            page.goto(base)
            find(page, query)
            list_inside(page)
        open_first(page)
        # A full-text result opens with the query in the box (`?terms=`).
        page.goto(page.url.split("?")[0].split("#")[0])
        find(page, query)
    except Error as e:
        status = page.get_by_role("status").all_inner_texts()
        return f"{page.url}: {str(e).splitlines()[0]} {status} {errors}"
    return f"script errors: {errors}" if errors else None


def main(argv):
    if len(argv) != 3 or not (Path(argv[1]) / "index.html").is_file():
        print(__doc__)
        return 2
    handler = functools.partial(Handler, directory=str(Path(argv[1]).resolve()))
    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    base, held = f"http://127.0.0.1:{server.server_address[1]}/site/", True
    with sync_playwright() as p:
        for engine in ENGINES:
            browser = getattr(p, engine).launch()
            why = check(browser, base, argv[2])
            browser.close()
            held = held and why is None
            print(f"search in {engine}: {'usable' if why is None else 'FAILS: ' + why}")
    server.shutdown()
    return 0 if held else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
