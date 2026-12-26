# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude Opus 5.6
"""The browser checks of the films (PILean's scenes) in the site's pages.

    python3 -I scripts/site_scenes.py SITE FILMS [--shots DIR] [--engine chromium|firefox|webkit]
        [--defects] [--workers N] [--chapters]

SITE is the generator's `html-multi` folder; FILMS the folder `films` that `lake exe
tdcsg-motion-out` writes: the pictures of each film at its pause points, at its still and at its
end, drawn from Lean without the animated file. Every page that shows a film is checked, the
chapters and the figures' own pages, and every film of FILMS must be in a chapter.

The checks are those of PILean's `tools/site/scene_page_browser.py`: the player runs, stops at each
step on the picture that Lean draws there, with that step's caption shown and said, goes to its end
and stops there, plays again, waits on its still under reduced motion, and leaves the stills with
their captions where nothing moves. One of them is replaced. PILean lets a film run where scripts
are off; this site shows its still there (`book.css`), since it has no controls then. So
`still_checks` here requires, without scripts, in print and with neither scripts nor motion, that
the moving picture is hidden, that the still in its place is the film's still and that every step
is there with its picture and caption. On a phone (`phone_checks`) the picture, the controls and the
captions must lie in the window.

The pictures are compared pixel by pixel with PILean's tolerance. A browser stretches an `img` to
whole pixels and smooths edges by where they lie on the pixels, so the drawing is shown for the
comparison as the page shows its picture (`differs`): by the same kind of element, at the same size
and the same fraction of a pixel, after the film is moved down to a whole pixel (`WHOLE`).

With `--defects`, changes are planted in the first chapter page with a film, and each must fail the
check named for it. `--workers N` checks N pages at a time, each in its own browser. `--chapters` leaves
out the figures' own pages, which show the same files as the chapters with the same player.
"""
import base64
import concurrent.futures
import http.server
import json
import math
import os
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / ".lake/packages/pilean/tools/site"))

import scene_page_browser  # noqa: E402
import site_browser  # noqa: E402
from playwright.sync_api import TimeoutError  # noqa: E402

SCENE = "data-pilean-scene"

# What stands at the place of the picture, and the boxes of the film's parts.
STAGE = """id => {
  const root = document.getElementById(id + '-motion');
  const still = root.querySelector('.pilean-motion-stage .pilean-motion-still');
  const shown = e => e.checkVisibility({visibilityProperty: true, opacityProperty: true}) &&
    e.getBoundingClientRect().width > 2;
  const pictures = still ? [...still.querySelectorAll('svg, img')].filter(shown) : [];
  const parts = [...root.querySelectorAll('svg.pilean-motion-live, .pilean-player, ' +
    '.pilean-player button, .pilean-player input, .pilean-player-caption')]
    .filter(shown).map(e => { const r = e.getBoundingClientRect();
      return [e.className.baseVal ?? e.className, r.left, r.right]; });
  const moving = root.querySelector('svg.pilean-motion-live');
  return {stills: pictures.length, moving: shown(moving), width: document.documentElement.clientWidth, parts}; }"""


# The parts of the film `id` that show its steps: its list of stills, or, on the film's own page, the
# page's.
ITEMS = "[id='{0}-motion'] .pilean-motion-key, " \
    "main:has([id='{0}-motion'].pilean-motion-bare) .pilean-page-motion-key"

# How many of the elements have a picture that shows and a caption that shows.
LISTED = """items => { const shown = e => e.checkVisibility({visibilityProperty: true,
    opacityProperty: true}) && e.getBoundingClientRect().width > 2;
  return items.filter(i => [...i.querySelectorAll('svg, img')].filter(e => shown(e) &&
      !e.closest('.pilean-motion-key-caption')).length === 1 &&
    [...i.querySelectorAll('.pilean-motion-key-caption')].some(
      c => shown(c) && c.textContent.trim())).length; }"""

# Moves the figure of an element down so that the element starts at a whole pixel of the page.
WHOLE = """e => { const box = e.closest('figure, .pilean-motion, li'), y = e.getBoundingClientRect()
    .top + window.scrollY, up = parseFloat(getComputedStyle(box).marginTop);
  box.style.marginTop = (up + Math.ceil(y - 0.001) - y) + 'px'; }"""

# The element's tag, the fractions of a pixel at which it starts, and its size.
PLACE = """e => { const r = e.getBoundingClientRect(), y = r.top + window.scrollY;
  return [e.tagName.toLowerCase(), r.left - Math.floor(r.left), y - Math.floor(y + 0.001), r.width,
    r.height]; }"""


# PILean's state of a film, with one measure for each formula of a caption: the site cuts a formula at the
# places where its line can break, and a root is a picture in the picture.
scene_page_browser.STATE = scene_page_browser.STATE.replace(
    ".bp_math_static svg", ".bp_math_static > svg:not(svg ~ svg)")
assert "svg:not(svg ~ svg)" in scene_page_browser.STATE

NEW_PAGE = site_browser.new_page


def new_page(browser, **kw):
    """A page as `site_browser.new_page` opens it. The chapter on the verification asks for a record
    that only the published site has, so every page gets an empty one: the chapter then says that there
    is none, without an error in the console. A page has a minute to load: a busy machine that opens
    several at a time can need more than the limit of the other steps, which stays as it is."""
    ctx, page = NEW_PAGE(browser, **kw)
    ctx.set_default_navigation_timeout(60000)
    ctx.route("**/verification.json",
              lambda r: r.fulfill(body="{}", content_type="application/json"))
    return ctx, page


site_browser.new_page = new_page

# Several browsers at a time ask the server of `site_browser.serve` for every picture of a page, each
# in a connection of its own: so many may wait for it (Python's own limit is 5).
http.server.ThreadingHTTPServer.request_queue_size = 128

# How often `goto` opens a page, and how many milliseconds each time it waits for the browser's
# signal that the network is idle.
OPENINGS, QUIET = 3, 30000


def goto(page, url):
    """Opens a page and waits for the browser's signal that its network is idle, as
    `site_browser.goto` does. On a busy machine the signal sometimes does not come although no
    request is open; then the page is opened again, and the output says so, with the requests that
    are open. After `OPENINGS` times the error stands."""
    waiting = {}
    end = lambda r: waiting.pop(r, None)  # noqa: E731
    events = [("request", lambda r: waiting.update({r: r.url})), ("requestfinished", end),
              ("requestfailed", end)]
    for event, handler in events:
        page.on(event, handler)
    try:
        for opening in range(1, OPENINGS + 1):
            waiting.clear()
            try:
                page.goto(url)
                page.wait_for_load_state("networkidle", timeout=QUIET)
                return
            except TimeoutError:
                print(f"note: {url} is not reported idle (opening {opening} of {OPENINGS}); "
                      f"requests open: {sorted(waiting.values())[:5]}", flush=True)
                if opening == OPENINGS:
                    raise
    finally:
        for event, handler in events:
            page.remove_listener(event, handler)


site_browser.goto = goto

# Chromium moves parts of a playing film as finished images and smooths them where they lie at a
# fraction of a pixel, which can change more pixels of small texts than `STRAY`. So a picture that
# differs is compared again at `FINE` times the resolution, where it must agree. What is missing or
# at another place differs at both.
FINE = 2


class SiteScenes(scene_page_browser.Scenes):
    """The scenes of a page of this site."""

    def differs(self, shot, name, theme, place=None):
        """How many pixels of `shot` are not those of the drawing `name`, shown as the page shows its
        picture: `place` is the element's tag, its left and top fractions of a pixel and its size;
        without it, those of the moving picture of the film, which Chromium shows once more at `FINE`
        times the resolution if they differ."""
        film = name.rsplit("-", 1)[0]
        off = self.differs_from(self.judge, shot, name, theme, place or self.places[film])
        if place or 0 <= off <= scene_page_browser.STRAY or \
                self.browser.browser_type.name != "chromium":
            return off
        page, live = self.lives[film]
        size = page.viewport_size
        cdp = page.context.new_cdp_session(page)
        cdp.send("Emulation.setDeviceMetricsOverride", {**size, "deviceScaleFactor": FINE,
                                                        "mobile": False})
        page.wait_for_timeout(300)
        box = live.evaluate("e => { const r = e.getBoundingClientRect(); return [r.left + scrollX, "
                            "r.top + scrollY, r.width, r.height, devicePixelRatio]; }")
        data = cdp.send("Page.captureScreenshot", {"captureBeyondViewport": False, "clip": {
            "x": math.floor(box[0]), "y": math.floor(box[1] + 0.001), "width": math.ceil(box[2]),
            "height": math.ceil(box[3]), "scale": 1}})["data"]
        cdp.send("Emulation.setDeviceMetricsOverride", {**size, "deviceScaleFactor": 1,
                                                        "mobile": False})
        cdp.detach()
        if self.fine is None:
            self.fine = self.browser.new_page(viewport={"width": 1440, "height": 900},
                                              device_scale_factor=FINE)
        return self.differs_from(self.fine, base64.b64decode(data), name, theme, self.places[film])

    def differs_from(self, judge, shot, name, theme, place):
        """As `differs`, with the page `judge` for the drawing, whose resolution is that of `shot`."""
        tag, x, y, w, h = place
        text = (Path(self.directory) / f"{name}-{theme}.svg").read_text(encoding="utf-8")
        style = f"position:absolute;display:block;left:{x}px;top:{y}px;width:{w}px;height:{h}px"
        if tag == "svg":
            text = text[text.index("<svg"):]
            body = text.replace("<svg", f'<svg style="{style}"', 1)
        else:
            data = base64.b64encode(text.encode()).decode()
            body = f'<img style="{style}" src="data:image/svg+xml;base64,{data}">'
        judge.set_content(f'<body style="margin:0">{body}')
        judge.evaluate("() => Promise.all([...document.images].map(i => i.decode()))")
        size = judge.evaluate(
            """async d => { const i = new Image(); i.src = 'data:image/png;base64,' + d;
              await i.decode(); return [i.width, i.height]; }""", base64.b64encode(shot).decode())
        scale = judge.evaluate("() => devicePixelRatio")
        want = judge.screenshot(clip={"x": 0, "y": 0, "width": size[0] / scale,
                                      "height": size[1] / scale})
        return judge.evaluate(scene_page_browser.UNEXPLAINED, [
            base64.b64encode(shot).decode(), base64.b64encode(want).decode()])

    def open(self, **kw):
        ctx, page = super().open(**kw)
        self.places, self.lives, self.fine = {}, {}, None
        # From the top of the page down, since a film that moves down moves what is below it.
        films = page.locator("svg.pilean-motion-live")
        for i in range(films.count()):
            films.nth(i).evaluate(WHOLE)
        for s in self.scenes:
            live = page.locator(f"[id='{self.prefixes[s['id']]}-motion'] svg.pilean-motion-live")
            self.places[s["id"]] = live.evaluate(PLACE)
            self.lives[s["id"]] = page, live
        # PILean's check starts a film a little before its end and looks after 900 ms whether it has
        # stopped. On a busy machine the clock of the page can take longer to get there.
        wait = page.wait_for_timeout

        def patient(ms):
            wait(ms)
            if ms == 900:
                late = """() => [...document.querySelectorAll('svg.pilean-motion-live')].some(
                  s => !s.animationsPaused() && s.closest('.pilean-motion').querySelector(
                    '.pilean-player') && s.getCurrentTime() > 0.9 * Number(s.closest(
                    '.pilean-motion').querySelector('.pilean-player').dataset.last))"""
                for _ in range(40):
                    if not page.evaluate(late):
                        break
                    wait(250)
        page.wait_for_timeout = patient
        return ctx, page

    def picture_is(self, label, what, locator, name, theme):
        """The picture at `locator` is the drawing `name`."""
        if locator.count() == 0:
            self.c.check(f"{label}: {what}", False, "no picture")
            return
        locator.first.evaluate(WHOLE)
        place = locator.first.evaluate(PLACE)
        locator.first.scroll_into_view_if_needed()
        # The picture of a list is loaded only when it comes into the window. The wait is not one of
        # the page: Firefox runs no timer in a page whose scripts are off.
        for _ in range(100):
            if locator.first.evaluate("e => e.tagName !== 'IMG' || (e.complete && e.naturalWidth > 0)"):
                break
            locator.page.wait_for_timeout(100)
        locator.page.wait_for_timeout(200)
        off = self.differs(locator.first.screenshot(), name, theme, place)
        self.c.check(f"{label}: {what}", 0 <= off <= scene_page_browser.STRAY, f"{off} pixels")

    def still_checks(self, theme):
        for how, kw in [("without scripts", {"java_script_enabled": False}),
                        ("without scripts, with reduced motion",
                         {"java_script_enabled": False, "reduced_motion": "reduce"}),
                        ("in print", {})]:
            ctx, page = self.open(color_scheme=theme, **kw)
            if how == "in print":
                page.emulate_media(media="print")
            page.wait_for_timeout(300)
            paper = "light" if how == "in print" else theme
            for s in self.scenes:
                ident, n = self.prefixes[s["id"]], len(s["pauses"])
                label = f"{s['id']} ({theme}, {how})"
                st = page.evaluate(scene_page_browser.STATE, ident)
                items = page.locator(ITEMS.format(ident))
                self.c.check(f"{label}: every step has its picture and caption, there is no control "
                             "and the moving picture is hidden",
                             items.count() == n and items.evaluate_all(LISTED) == n and
                             not st["controls"] and not page.evaluate(STAGE, ident)["moving"],
                             str(st))
                root = page.locator(f"[id='{ident}-motion']")
                if how == "without scripts":
                    self.c.check(f"{label}: the still stands in the picture's place",
                                 page.evaluate(STAGE, ident)["stills"] == 1)
                    self.picture_is(label, "the still in the picture's place is the film's",
                                    root.locator(".pilean-motion-stage .pilean-motion-still "
                                                 ":is(svg, img):visible"), f"{s['id']}-{n}", theme)
                for k in range(n):
                    self.picture_is(label, f"the picture of step {k + 1} is the film's",
                                    items.nth(k).locator(":is(svg, img):visible"),
                                    f"{s['id']}-{k}", paper)
            ctx.close()

    def phone_checks(self):
        ctx, page = site_browser.new_page(self.browser, viewport={"width": 390, "height": 844})
        if self.body is not None:
            page.route(self.url, lambda r: r.fulfill(body=self.body, content_type="text/html"))
        page.goto(self.url)
        for s in self.scenes:
            ident = self.prefixes[s["id"]]
            page.locator(f"[id='{ident}-motion']").scroll_into_view_if_needed()
            page.wait_for_timeout(300)
            st = page.evaluate(STAGE, ident)
            out = [p for p in st["parts"] if p[1] < -0.5 or p[2] > st["width"] + 0.5]
            self.c.check(f"{s['id']} (390 px): the picture, the controls and the caption are in the "
                         "window", len(st["parts"]) > 3 and not out, str(out or st))
        ctx.close()

    def all(self, shots=None):
        super().all(shots)
        self.c.section("phone", self.phone_checks)


def scene_pages(site):
    """The addresses, relative to the site's root, of its pages that show a film."""
    out = []
    for page in sorted(Path(site).rglob("index.html")):
        if SCENE in re.sub(r"(?s)<(script|style)\b.*?</\1>", "", page.read_text(encoding="utf-8")):
            rel = page.parent.relative_to(site).as_posix()
            out.append("" if rel == "." else rel + "/")
    return out


def prefixes_of(text, films):
    """The ids of the films' markup in a page, by the names of their files."""
    found = {}
    for wrapper in re.finditer(rf'<div class="pilean-motion[^>]*{SCENE}[^>]*id="([^"]+)-motion"',
                               text):
        file = re.compile(r'data-pilean-file="([^"]+)-live\.svg"').search(text, wrapper.end())
        for film in films:
            if file and re.search(rf"(^|[./]){re.escape(film['id'])}$", file.group(1)):
                found[film["id"]] = wrapper.group(1)
    return found


# Planted defects of a page: a name, the text to replace, what replaces it, and words of the check
# that must fail.
DEFECTS = [
    ("the film waits on its start", r'data-poster="[^"]+"', 'data-poster="0"',
     "waits on its poster"),
    ("the bar ends too early", r'data-last="[^"]+"', 'data-last="9"', "the end of the bar"),
    ("a caption is another one", r'(<p class="pilean-player-caption"[^>]*>Step \d+ of \d+: )',
     r"\1Not so: ", "at each step the picture"),
    ("the controls are there without scripts", r'class="pilean-player" hidden ',
     'class="pilean-player" ', "there is no control"),
    ("the still is not shown without scripts", r'class="pilean-motion-still',
     'hidden class="pilean-motion-still', "the still stands in the picture's place"),
    ("the film is wider than a phone", r'(<svg[^>]*class="[^"]*pilean-motion-live)',
     r'<style>svg.pilean-motion-live{min-width:600px!important}</style>\1', "are in the window"),
]


def page_checks(site, directory, base, url, films, engine, shots=None):
    """The checks of the page `url` with a browser of its own: the verdicts, and the ids of the films
    that the page shows."""
    from playwright.sync_api import sync_playwright
    c = site_browser.Checks(keep=True)
    text = (Path(site) / url / "index.html").read_text(encoding="utf-8")
    prefixes = prefixes_of(text, films)
    shown = len(re.findall(rf'<div class="pilean-motion[^>]*{SCENE}', text))
    c.check(f"{url}: every film of the page is one that the checks know",
            0 < shown == len(prefixes), f"{shown} films, known: {sorted(prefixes)}")
    here = [f for f in films if f["id"] in prefixes]
    with sync_playwright() as p:
        browser = site_browser.launch(p, engine)
        SiteScenes(c, browser, directory, base + url, here, prefixes, site=True).all(shots)
        browser.close()
    return c, set(prefixes)


def defect_checks(site, directory, base, url, films, engine):
    """The planted defects, in the first film of the page `url`: the verdicts."""
    from playwright.sync_api import sync_playwright
    c = site_browser.Checks(keep=True)
    text = (Path(site) / url / "index.html").read_text(encoding="utf-8")
    prefixes = prefixes_of(text, films)
    here = [f for f in films if f["id"] in prefixes][:1]
    with sync_playwright() as p:
        browser = site_browser.launch(p, engine)
        for what, old, new, words in DEFECTS:
            kept = site_browser.Checks(keep=True)
            SiteScenes(kept, browser, directory, base + url, here, prefixes,
                       re.sub(old, new, text), site=True).all()
            failed = [x for x in kept.lines if x.startswith("FAIL")]
            c.check(f"defect noticed: {what}",
                    re.search(old, text) and any(words in x for x in failed),
                    f"{[x[:120] for x in failed]}")
        browser.close()
    return c


def main(argv):
    rest, shots, workers = list(argv), None, 1
    try:
        engine = site_browser.engine_option(rest)
        defects, only_chapters = "--defects" in rest, "--chapters" in rest
        rest = [a for a in rest if a not in ("--defects", "--chapters")]
        if "--shots" in rest:
            i = rest.index("--shots")
            shots = rest[i + 1]
            del rest[i:i + 2]
        if "--workers" in rest:
            i = rest.index("--workers")
            workers = max(1, int(rest[i + 1]))
            del rest[i:i + 2]
        site, directory = rest
    except (ValueError, IndexError) as e:
        print(f"site_scenes.py: {e}\n" + __doc__.split("\n\n")[1])
        return 2
    if shots:
        os.makedirs(shots, exist_ok=True)
    films = json.loads((Path(directory) / "scenes.json").read_text(encoding="utf-8"))
    c = site_browser.Checks()
    pages = scene_pages(site)
    chapters = [url for url in pages if not url.startswith("Figures/")]
    if only_chapters:
        pages = chapters
    server, base = site_browser.serve(site)
    in_chapters = set()
    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        jobs = [(url in chapters, pool.submit(page_checks, site, directory, base, url, films, engine,
                                              shots if url in chapters else None))
                for url in chapters + [url for url in pages if url not in chapters]]
        if defects:
            jobs.append((False, pool.submit(defect_checks, site, directory, base, chapters[0], films,
                                            engine)))
        for chapter, job in jobs:
            done = job.result()
            part, found = done if isinstance(done, tuple) else (done, set())
            for line in part.lines:
                c.say(line)
            c.count += part.count
            c.failed += part.failed
            if chapter:
                in_chapters |= found
    server.shutdown()
    c.check("every film is in a chapter", in_chapters == {f["id"] for f in films},
            f"missing: {sorted({f['id'] for f in films} - in_chapters)}")
    print(f"films in the site ({engine}): {c.count - c.failed} of {c.count} hold")
    return 1 if c.failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
