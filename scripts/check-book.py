"""Check in a browser that the pages of the site read as a book.

    python3 scripts/check-book.py _out/site/html-multi [SHOTS]

On every chapter page: in a wide window the Lean code of a statement is shown beside its words, first
lines level and columns apart, and in a narrow one it is folded; the layout follows the window and
what the reader opened stays open; the numbers of uses cover nothing. A proof opens and closes by click and by keyboard, a link into a proof or
to a Lean declaration opens what holds it, every proof prints open, a page prints
dark on white from either theme, with the steps of its animations side by side, and without scripts
proofs still open and the Lean code is shown. No page scrolls sideways at desktop and phone width, a formula
wider than its column scrolls inside its own box, punctuation stays with its formula, the text
colours have the contrast of WCAG AA in both themes, and no font is fetched from another host.
SHOTS is a folder for screenshots of the pages named in `SHOWN`. Needs Playwright for Python with its Chromium.
"""
import functools
import http.server
import sys
import threading
from pathlib import Path

from playwright.sync_api import sync_playwright

site = Path(sys.argv[1]).resolve()
shots = Path(sys.argv[2]).resolve() if len(sys.argv) > 2 else None
SHOWN = ["Walls/"]
PROOF = "main .bp_sbs_run details.bp_kind_proof_wrapper"

# The least contrast between the text of the page and what lies behind it, over all visible text
# elements outside pictures and code panels: [ratio, text, colour, background].
CONTRAST = """() => {
  const parse = c => { const m = c.match(/[\\d.]+/g).map(Number); return m.length > 3 ? m : [...m, 1] }
  const lum = c => { const [r, g, b] = c.map(v => (v /= 255) <= .04045 ? v / 12.92 : ((v + .055) / 1.055) ** 2.4)
    return .2126 * r + .7152 * g + .0722 * b }
  const ground = e => { for (; e; e = e.parentElement) {
      const c = parse(getComputedStyle(e).backgroundColor); if (c[3] > .99) return c } return [255, 255, 255, 1] }
  let least = [99]
  for (const e of document.querySelectorAll('#toc *, header *, main *')) {
    if (e.closest('svg, math, .bp_math_source, .hl, script, style, [hidden], .bp_graph_fullwidth, .bp_status_glyph') || !e.checkVisibility({ opacityProperty: true })) continue
    if (![...e.childNodes].some(n => n.nodeType === 3 && n.data.trim())) continue
    const c = parse(getComputedStyle(e).color), g = ground(e)
    const over = c.slice(0, 3).map((v, i) => v * c[3] + g[i] * (1 - c[3]))
    const [a, b] = [lum(over), lum(g.slice(0, 3))].sort((x, y) => y - x)
    const ratio = (a + .05) / (b + .05)
    if (ratio < least[0]) least = [ratio, e.textContent.trim().slice(0, 40), e.className, String(over), String(g)]
  }
  return least
}"""

# Formulas wider than the box around them that neither fit nor scroll.
# Where a film plays, the list of its steps is there for screen readers only, one pixel wide.
CUT_FORMULAS = """() => [...document.querySelectorAll('main .bp_math')].filter(m => {
    if (m.closest('.pilean-motion-keys')?.getBoundingClientRect().width <= 2) return false
    const box = m.closest('p, li, td, th, .bp_content'); if (!box || !m.checkVisibility()) return false
    const inner = [...m.querySelectorAll('svg')].filter(s => !s.parentElement.closest('svg'))
    const right = Math.max(...inner.map(s => s.getBoundingClientRect().right))
    if (right <= box.getBoundingClientRect().right + 1.5) return false
    for (let e = m; e && e !== document.body; e = e.parentElement)
      if (/auto|scroll/.test(getComputedStyle(e).overflowX)) return false
    return true }).map(m => m.textContent.slice(-60))"""

# Formulas in running text whose closing punctuation has gone to the next line.
STRAY = """() => [...document.querySelectorAll('main .bp_math.inline')].filter(m => {
    const next = m.nextSibling, last = [...m.children].filter(e => e.tagName === 'svg').pop()
    if (!last || !m.checkVisibility() || next?.nodeType !== 3 || !/^[.,;:)]/.test(next.data)) return false
    const range = document.createRange(); range.setStart(next, 0); range.setEnd(next, 1)
    return range.getBoundingClientRect().left < last.getBoundingClientRect().left
  }).map(m => m.textContent.slice(-40))"""

# Statements with Lean code that are not laid out as `pair` says (side by side, or in one column),
# and numbers of uses that reach out of their statement or lie over text: [statement, what is wrong].
LAYOUT = """pair => [...document.querySelectorAll('main .bp_sbs_run > .bp_sbs')].flatMap(node => {
    const bad = [], name = node.querySelector('.bp_heading_title_row')?.textContent.trim()
    const box = e => e.getBoundingClientRect(), grid = box(node.querySelector('.bp_sbs_grid'))
    const line = e => { const texts = document.createTreeWalker(e, NodeFilter.SHOW_TEXT)
      while (texts.nextNode()) if (texts.currentNode.data.trim()) {
        const range = document.createRange(); range.selectNodeContents(texts.currentNode)
        return range.getClientRects()[0] } }
    const words = node.querySelector('.bp_sbs_informal > div.bp_wrapper')
    const lean = node.querySelector('.bp_sbs_formal'), code = lean?.querySelector('code.hl')
    if (words && code) {
      const shown = code.checkVisibility({ contentVisibilityAuto: true }) && box(code).height > 0
      if (shown !== pair) bad.push(shown ? 'the Lean code is not folded' : 'the Lean code is hidden')
      if (pair && shown) {
        if (box(words).right > box(code).left - 8) bad.push('the columns overlap')
        const [a, b] = [line(words.querySelector('.bp_caption')), line(code)]
        if (Math.abs(a.bottom - b.bottom) > 6) bad.push(`first lines at ${a.bottom} and ${b.bottom}`)
        const column = box(lean).right
        if ([...lean.querySelectorAll('code.hl')].some(c => c.checkVisibility() && c.scrollWidth > c.clientWidth + 1
            || box(c).right > column + 1)) bad.push('Lean code reaches out of its column')
      }
    }
    const uses = words?.querySelector('.bp_extras')
    if (uses?.checkVisibility() && box(uses).height) {
      const u = box(uses)
      if (u.bottom > grid.bottom + 1 || u.right > grid.right + 1) bad.push('the numbers of uses reach out')
      for (const e of node.querySelectorAll('.bp_content > *, summary > .bp_heading_title_row, .td_lean > summary, .hl')) {
        const o = e.checkVisibility({ contentVisibilityAuto: true }) && box(e)
        if (o && o.width && Math.min(o.right, u.right) - Math.max(o.left, u.left) > 1
            && Math.min(o.bottom, u.bottom) - Math.max(o.top, u.top) > 3) { bad.push('the numbers of uses cover text'); break }
      }
    }
    return bad.map(b => [name, b]) })"""

# Whether the hyphenated words of the front page's title each stand on one line.
TITLE = """() => { const title = document.querySelector('main .titlepage > h1')
  const texts = document.createTreeWalker(title, NodeFilter.SHOW_TEXT)
  while (texts.nextNode()) for (const word of texts.currentNode.data.matchAll(/[^\\s-]+-[^\\s-]+/g)) {
    const range = document.createRange()
    range.setStart(texts.currentNode, word.index); range.setEnd(texts.currentNode, word.index + word[0].length)
    const tops = new Set([...range.getClientRects()].map(r => Math.round(r.top)))
    if (tops.size > 1) return false }
  return true }"""

# The steps of the animations that take more than half the width of their figure.
WIDE_STEPS = """() => [...document.querySelectorAll('main .pilean-motion-keys')].filter(keys =>
    [...keys.children].some(step => step.getBoundingClientRect().width > keys.clientWidth / 2))
  .map(keys => keys.id)"""


class Quiet(http.server.SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


server = http.server.ThreadingHTTPServer(("127.0.0.1", 0),
                                         functools.partial(Quiet, directory=str(site)))
threading.Thread(target=server.serve_forever, daemon=True).start()
base = f"http://127.0.0.1:{server.server_port}/"
pages = sorted(str(p.parent.relative_to(site)) + "/" for p in site.glob("*/index.html"))
pages = ["" if p == "./" else p for p in pages if not p.startswith("-")] + [""]
chapters = [p for p in pages if '<details class="bp_wrapper bp_kind_proof_wrapper' in (site / p / "index.html").read_text()]
moved = [p for p in pages if 'http-equiv="refresh"' in (site / p / "index.html").read_text()]
pages = [p for p in pages if p not in moved]
assert chapters, "no page has a proof"
problems = []


def expect(condition, message):
    if not condition:
        problems.append(message)


def open_page(browser, page, **options):
    """A new page of the site, loaded, and its context."""
    context = browser.new_context(**{"viewport": {"width": 1280, "height": 900}, **options})
    tab = context.new_page()
    tab.goto(base + page, wait_until="load")
    return context, tab


def check_layout(browser, page):
    """The two layouts of the statements of a chapter, and the change from one to the other."""
    context, tab = open_page(browser, page, viewport={"width": 1440, "height": 900})

    def layout(pair):
        """What is wrong with the layout, once the script has followed the window."""
        for _ in range(25):
            tab.wait_for_timeout(200)
            bad = tab.evaluate(LAYOUT, pair)
            if not bad:
                break
        return bad

    def resize(width):
        tab.set_viewport_size({"width": width, "height": 900})
        bad = layout(width >= 1280)
        expect(not bad, f"{page} at {width} px: {bad[:3]}")

    folded = tab.locator("main .td_lean")
    for width in (1440, 1280, 1024, 390):
        resize(width)
    if folded.count():
        folded.first.locator(":scope > summary").click()
        opened = "d => d.open"
        expect(folded.first.evaluate(opened), f"{page}: a click does not open the Lean code")
        tab.set_viewport_size({"width": 1440, "height": 900})
        bad = layout(True)
        expect(not bad, f"{page} widened: {bad[:3]}")
        tab.set_viewport_size({"width": 390, "height": 900})
        tab.wait_for_timeout(1000)
        expect(folded.first.evaluate(opened), f"{page}: resizing folds the Lean code the reader opened")
        expect(tab.locator("main .td_lean[open]").count() == 1,
               f"{page}: resizing opens Lean code the reader did not open")
    context.close()


def settled(proof, state):
    """Wait until the proof is open or closed and its animation has ended."""
    proof.page.wait_for_function(
        "([d, s]) => d.open === s && !d.hasAttribute('data-bp-animating')",
        arg=[proof.element_handle(), state], timeout=5000)


with sync_playwright() as p:
    browser = p.chromium.launch()
    for page in chapters:
        check_layout(browser, page)
        context, tab = open_page(browser, page)
        proofs = tab.locator(PROOF)
        expect(tab.locator(PROOF + "[open]").count() == 0, f"{page}: a proof is open at first")
        for i in range(proofs.count()):
            proof, name = proofs.nth(i), f"{page} proof {i + 1}"
            summary = proof.locator(":scope > summary")
            body = proof.locator(":scope > .bp_content")
            try:
                expect(not body.is_visible(), f"{name}: shown while folded")
                summary.click()
                settled(proof, True)
                expect(body.is_visible(), f"{name}: a click does not show it")
                for key, state in (("Enter", False), ("Space", True), ("Enter", False)):
                    summary.focus()
                    tab.keyboard.press(key)
                    settled(proof, state)
            except Exception as error:
                problems.append(f"{name}: {str(error).splitlines()[0]}")
        # Links: to a proof's own anchor, to a place inside it, to a Lean declaration.
        proof_id = proofs.first.evaluate("d => d.id || (d.id = 'proof-anchor')")
        inner = proofs.first.evaluate("""d => { const e = d.querySelector('.bp_content [id]')
            || d.querySelector('.bp_content p'); return e.id || (e.id = 'inside-proof') }""")
        for target, what in ((inner, "a place inside a proof"), (proof_id, "a proof")):
            tab.evaluate("id => { document.querySelectorAll('main details').forEach(d => d.open = false);"
                         " location.hash = ''; location.hash = '#' + id }", target)
            try:
                settled(proofs.first, True)
            except Exception:
                problems.append(f"{page}: a link to {what} does not open it")
        context.close()
        declaration = None
        context, tab = open_page(browser, page, viewport={"width": 390, "height": 900})
        if tab.locator("main .td_lean .bp_decl_source[id]").count():
            declaration = tab.locator("main .td_lean .bp_decl_source[id]").first.get_attribute("id")
            expect(tab.locator("main .td_lean[open]").count() == 0, f"{page}: Lean is open at first")
            tab.goto("about:blank")
            tab.goto(base + page + "#" + declaration, wait_until="load")
            expect(tab.locator(f'[id="{declaration}"]').is_visible(),
                   f"{page}: a link to a Lean declaration does not open it")
        context.close()
        # On paper every proof is open, none of them opened by the reader.
        context, tab = open_page(browser, page)
        tab.emulate_media(media="print")
        tab.wait_for_timeout(200)  # visibility of content is settled with the next frame
        hidden = tab.evaluate("""s => [...document.querySelectorAll(s)].filter(d => {
            const b = d.querySelector(':scope > .bp_content')
            return !b.checkVisibility({contentVisibilityAuto: true}) || b.getBoundingClientRect().height < 10
          }).length""", PROOF)
        expect(hidden == 0, f"{page}: {hidden} proofs do not print")
        context.close()
        # From the dark theme too it prints dark on white, its figures with it, and the steps of an
        # animation side by side; afterwards the reader's theme is back.
        context, tab = open_page(browser, page, viewport={"width": 720, "height": 960})
        theme = "document.documentElement.getAttribute('data-theme')"
        tab.evaluate("document.documentElement.setAttribute('data-theme', 'dark')")
        tab.evaluate("dispatchEvent(new Event('beforeprint'))")
        tab.emulate_media(media="print")
        tab.wait_for_timeout(200)
        least = tab.evaluate(CONTRAST)
        expect(least[0] >= 4.5, f"{page} printed from the dark theme: contrast {least}")
        expect(tab.evaluate(theme) == "light", f"{page}: the dark theme prints dark figures")
        wide = tab.evaluate(WIDE_STEPS)
        expect(not wide, f"{page}: steps of animations print at full size: {wide}")
        tab.evaluate("dispatchEvent(new Event('afterprint'))")
        expect(tab.evaluate(theme) == "dark", f"{page}: printing changes the theme")
        context.close()
        # Without scripts.
        context, tab = open_page(browser, page, java_script_enabled=False)
        proofs = tab.locator(PROOF)
        # Without the scripts a proof may stand after its node instead of inside it.
        plain = tab.locator("main details.bp_kind_proof_wrapper")
        expect(plain.count() > 0, f"{page}: no proof without scripts")
        plain.first.locator(":scope > summary").click()
        expect(plain.first.locator(":scope > .bp_content").is_visible(),
               f"{page}: a proof does not open without scripts")
        if declaration:
            expect(tab.locator(f'[id="{declaration}"]').is_visible(),
                   f"{page}: the Lean code is hidden without scripts")
        context.close()
    for page in pages:
        for width in (1280, 390):
            for scheme in ("light", "dark"):
                context = browser.new_context(viewport={"width": width, "height": 900},
                                              color_scheme=scheme)
                tab = context.new_page()
                fonts = []
                tab.on("request", lambda r: fonts.append(r.url)
                       if r.resource_type == "font" and not r.url.startswith(base) else None)
                tab.goto(base + page, wait_until="load")
                where = f"{page or 'front page'} at {width} px, {scheme}"
                tab.evaluate("document.querySelectorAll('main details').forEach(d => d.open = true)")
                wide = tab.evaluate("document.documentElement.scrollWidth - innerWidth")
                expect(wide <= 0, f"{where}: {wide} px too wide")
                cut = tab.evaluate(CUT_FORMULAS)
                expect(not cut, f"{where}: formulas cut off: {cut[:3]}")
                if page == "":
                    expect(tab.evaluate(TITLE), f"{where}: the title breaks inside a hyphenated word")
                stray = tab.evaluate(STRAY)
                expect(not stray, f"{where}: punctuation parted from its formula: {stray[:3]}")
                least = tab.evaluate(CONTRAST)
                expect(least[0] >= 4.5, f"{where}: contrast {least}")
                expect(not fonts, f"{where}: fonts from elsewhere: {fonts}")
                if shots and page in SHOWN:
                    shots.mkdir(parents=True, exist_ok=True)
                    name = f"{page.strip('/')}-{width}-{scheme}"
                    tab.screenshot(path=shots / f"{name}-open.png", full_page=True)
                    tab.reload(wait_until="load")
                    tab.wait_for_timeout(1000)
                    tab.screenshot(path=shots / f"{name}.png", full_page=True)
                context.close()
    browser.close()
server.shutdown()
if problems:
    sys.exit("\n".join(problems))
print(f"ok: {len(chapters)} chapters, {len(pages)} pages")
