# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, Claude Opus 5.5
"""Tests of the free-running check of the animations (`scripts/site_motion.py`), on a small
moving picture in Playwright's Chromium: a right picture holds, on a busy page too; a misplaced, a
missing or a stopped one fails, and so does one that is never read inside a rest."""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import site_motion  # noqa: E402
from playwright.sync_api import sync_playwright  # noqa: E402

SID = "dot-mw"
# An actor that rests at 0 and at 50, each for 1 s of a cycle of 3 s, and slides between them.
PICTURE = """<svg id="dot-mw" viewBox="0 0 100 20" width="400" height="80">
<g data-pilean-actor="dot-mw-a" data-pilean-anchor="5 5"><circle cx="5" cy="5" r="4"/>
<animateTransform attributeName="transform" type="translate" dur="3s" repeatCount="indefinite"
 keyTimes="0;0.3333;0.5;0.8333;1" values="0;0;%s;%s;0"/></g></svg>"""
SPEC = {"cycle": 3.0, "rests": [
    {"t": 0.5, "from": 0.0, "until": 1.0, "actors": [{"id": "a", "at": [5, 5]}]},
    {"t": 2.0, "from": 1.5, "until": 2.5, "actors": [{"id": "a", "at": [55, 5]}]}]}
# Every frame of the page takes `ms` milliseconds at least.
BUSY = """ms => { const frame = () => { const end = performance.now() + ms;
  while (performance.now() < end); requestAnimationFrame(frame); };
  requestAnimationFrame(frame); }"""


class FreeRunning(unittest.TestCase):
    """The verdicts of `site_motion.free_running`."""

    @classmethod
    def setUpClass(cls):
        cls.playwright = sync_playwright().start()
        cls.addClassCleanup(cls.playwright.stop)
        cls.browser = cls.playwright.chromium.launch()
        cls.addClassCleanup(cls.browser.close)

    def verdict(self, second=50, busy=0, script=None, timeout=None):
        """The problem found, `None` when the check holds, in a picture whose second place is
        `second`, on a page whose frames take `busy` milliseconds, after `script` has run."""
        page = self.browser.new_page()
        self.addCleanup(page.close)
        page.set_content(PICTURE % (second, second))
        if script:
            page.evaluate(script)
        if busy:
            page.evaluate(BUSY, busy)
        return site_motion.free_running(page, [SID], {SID: SPEC}, timeout)[SID][0]

    def test_right(self):
        self.assertIsNone(self.verdict())

    def test_right_on_a_busy_page(self):
        self.assertIsNone(self.verdict(busy=250))

    def test_misplaced(self):
        self.assertIn("0.1 px from its key", self.verdict(second=50.1))

    def test_misplaced_on_a_busy_page(self):
        self.assertIn("0.1 px from its key", self.verdict(second=50.1, busy=250))

    def test_missing_actor(self):
        self.assertIn("inf px", self.verdict(
            script="document.querySelector('[data-pilean-actor]').remove()"))

    def test_stopped_clock(self):
        self.assertIn("no two readings", self.verdict(
            script="document.querySelector('svg').pauseAnimations()", timeout=4))

    def test_never_read_inside_a_rest(self):
        self.assertIn("no two readings", self.verdict(busy=1200, timeout=8))

    def test_processes_of_the_workers(self):
        """PILean's page checks use this reading, wherever this file is imported."""
        self.assertIs(site_motion.motion_browser.free_running, site_motion.free_running)


if __name__ == "__main__":
    unittest.main()
