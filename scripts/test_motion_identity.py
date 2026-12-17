# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI GPT-6.3 Astra, Claude Opus 5.5
"""Tests of the comparisons of the archived animations (`scripts/motion_identity.py`)."""

import contextlib
import io
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import motion_identity as motion  # noqa: E402

ARCHIVE = Path(__file__).resolve().parent.parent / "blueprint/animations/published"
FILE = "TDCSGFigures/Levels/terminalCrossing-narrow-key-5.svg"


class Identity(unittest.TestCase):
    """Every change of an archived file must fail the comparison of the archive and of a site."""

    def setUp(self):
        """A site with the archived files and one other figure."""
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.site = Path(folder.name)
        self.figures = self.site / motion.FIGURES
        shutil.copytree(ARCHIVE, self.figures)
        shutil.move(self.figures / "manifest.json", self.site / motion.SITE_MANIFEST)
        (self.figures / "static.svg").write_text("<svg/>")
        self.listed = [{"path": "static.svg"}]
        self.manifest()

    def manifest(self):
        """Write the manifest of the rendered figures."""
        (self.figures / "manifest.json").write_text(json.dumps({"files": self.listed}))

    def check(self, what=motion.site, root=None):
        """Run one comparison without its output."""
        with contextlib.redirect_stdout(io.StringIO()):
            what(root or self.site)

    def refuse(self, words):
        """The comparison of the site must fail for the stated reason."""
        with self.assertRaisesRegex((ValueError, OSError), words):
            self.check()

    def test_accepts(self):
        """The archive, and a site that serves it."""
        self.check(motion.archive, ARCHIVE)
        self.check()

    def test_changed(self):
        """One more byte in any kind of file."""
        for path in (FILE, "TDCSGFigures/Chord/TDCSGFigures.wordLoop1.svg",
                     "TDCSGFigures/Lens/lensRadius-poster.pdf"):
            data = (self.figures / path).read_bytes()
            (self.figures / path).write_bytes(data + b"\n")
            self.refuse("differ from the archived bytes")
            (self.figures / path).write_bytes(data)

    def test_names(self):
        """A missing, a renamed, an additional and a linked file."""
        file = self.figures / FILE
        data = file.read_bytes()
        file.unlink()
        self.refuse("missing")
        file.symlink_to(ARCHIVE / FILE)
        self.refuse("not a regular file")
        file.unlink()
        file.with_name("moved.svg").write_bytes(data)
        self.refuse("extra")
        file.write_bytes(data)
        self.refuse("extra")

    def test_manifests(self):
        """The archived files are not listed as rendered ones, and their manifest is published."""
        self.listed.append({"path": FILE})
        self.manifest()
        self.refuse("lists an archived file")
        self.listed.pop()
        self.manifest()
        (self.site / motion.SITE_MANIFEST).write_text("{}")
        self.refuse("does not publish")

    def test_standalone(self):
        """The names alone are not enough."""
        root = self.site / "standalone"
        root.mkdir()
        for name in motion.names(False):
            (root / name).write_text(name)
        with self.assertRaisesRegex(ValueError, "differ from the archived bytes"):
            self.check(motion.standalone, root)


if __name__ == "__main__":
    unittest.main()
