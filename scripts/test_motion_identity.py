# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI GPT-6.3 Astra
"""Exercise the motion checks with temporary files, without a browser or a site build."""

from contextlib import redirect_stderr
import hashlib
import io
import json
import runpy
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import motion_identity as motion


class Identity(unittest.TestCase):
    """Use independent, small file contents for all wide, narrow and key paths."""

    def setUp(self):
        """Give each case its own directory."""
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)

    def command(self, *args):
        """Exercise the public command with its pinned digest intact."""
        return subprocess.run([sys.executable, "-I", "-B", motion.__file__, *args],
                              capture_output=True, text=True)

    def browser_script(self):
        """Load the real browser command with external browser packages isolated."""
        mocks = {name: Mock() for name in ("motion_browser", "site_browser", "playwright.sync_api")}
        with patch.dict(sys.modules, mocks), patch.object(sys, "path", sys.path.copy()):
            return runpy.run_path(str(Path(__file__).with_name("check-motion.py")))

    def test_browser_entry(self):
        """Both comparisons must stop the browser command before launch on a mismatch."""
        script = self.browser_script()
        main = script["main"]
        script["site_browser"].Checks.side_effect = AssertionError("comparison bypassed")
        site = self.root / "site"
        args = ["check-motion.py", str(site), "candidate"]
        with patch.object(motion, "standalone") as standalone, \
                patch.object(motion, "published", side_effect=ValueError("drift")) as published, \
                redirect_stderr(io.StringIO()):
            for option in (["--reference", "reference"], ["--reference=reference"]):
                with self.subTest(option=option):
                    standalone.reset_mock()
                    published.reset_mock()
                    self.assertEqual(main(args + option), 1)
                    standalone.assert_called_once_with(Path("candidate"), Path("reference"))
                    published.assert_called_once_with(site.resolve() / "-verso-data" / "pilean-figures")
            standalone.side_effect = ValueError("drift")
            self.assertEqual(main(args + ["--reference=reference"]), 1)
            self.assertEqual(published.call_count, 1)
        script["site_browser"].Checks.assert_not_called()

    def test_browser_options(self):
        """Bad flags cannot occupy the optional screenshot slot or disable comparisons."""
        script = self.browser_script()
        args = ["check-motion.py", "site", "candidate"]
        with patch.object(motion, "standalone") as standalone, redirect_stderr(io.StringIO()):
            for invalid in (
                ["--reference"], ["--reference="], ["--reference", ""], ["--reference= "],
                ["--ref=ref"], ["--referenc=ref"], ["--referance=ref"], ["--other"],
                ["--reference", "--workers", "2"], ["--reference=--other"],
                ["--reference=a", "--reference", "b"], ["--reference=a", "--reference=a"],
                ["--workers=1", "--workers", "1"], ["--workers="], ["--workers"],
                ["--workers=0"], ["--work=2"], ["--", "--reference=ref"], ["-r"], [""],
            ):
                with self.subTest(invalid=invalid):
                    self.assertEqual(script["main"](args + invalid), 2)
            standalone.assert_not_called()
        script["site_browser"].Checks.assert_not_called()
        main = script["main"]
        with patch.object(motion, "standalone") as standalone, \
                patch.object(motion, "published") as published, \
                patch.object(subprocess, "run", side_effect=[Mock(stdout="", stderr="", returncode=0),
                                                             StopIteration]) as run:
            with self.assertRaises(StopIteration):
                main(args + ["--workers", "2", "my shots"])
            standalone.assert_called_once_with(Path("candidate"), None)
            published.assert_not_called()
            command = run.call_args.args[0]
            self.assertEqual(command[-4:], ["--workers", "2", "--shots", "my shots"])

    def test_standalone(self):
        """Require both folders and check every file including JSON and poster bytes."""
        source, target = self.root / "source", self.root / "target"
        paths = list(motion.names(False))
        self.assertEqual(len(set(paths)), 325)
        for folder in (source, target):
            folder.mkdir()
            for p in paths:
                (folder / p).write_bytes(p.encode())
        # Equal, independently written inputs can both be stale.
        self.assertIn("inventory differs", self.command("standalone", target, source).stderr)
        self.assertEqual(self.command("standalone", target).returncode, 2)
        self.assertIn("shared reference", self.command("standalone", target, target).stderr)
        for suffix in ("-poster.png", ".json", "-key0.svg", ".svg"):
            name = "lensRadius-narrow" + suffix
            file = target / name
            file.write_bytes(name.encode() + b"\n")
            self.assertIn(name, self.command("standalone", target, source).stderr)
            file.write_bytes(name.encode())
        file.rename(target / "unexpected.svg")
        self.assertIn("unexpected.svg", self.command("standalone", target, source).stderr)

    def test_release_arguments(self):
        """Require unambiguous, separate archive and candidate inputs."""
        archive = ["--archive", "out", "raw", "published"]
        candidate = ["--candidate", "new", "render", "served"]
        for args in (archive, candidate, archive + candidate + archive,
                     archive + candidate + candidate, ["--arc", *archive[1:], *candidate],
                     archive + candidate[:-1], archive + candidate[:-1] + [""],
                     archive + candidate[:-1] + ["--help"]):
            with self.subTest(args=args):
                self.assertEqual(self.command("release-bytes", *args).returncode, 2)

    def test_archived_arguments(self):
        """Do not fall back to an ordinary comparison on absent or repeated evidence."""
        pair = ["--archive", "a", "b", "c", "--candidate", "d", "e", "f"]
        inputs = ["--inputs", "sources", "pictures", "text"]
        evidence = ["--evidence", "projection", "receipt", "summary", "errors"]
        for args in (inputs, evidence, inputs + evidence * 2, inputs * 2 + evidence,
                     inputs + evidence[:-1], inputs + ["--evid", *evidence[1:]]):
            with self.subTest(args=args):
                self.assertEqual(self.command("archived-release", *pair, *args).returncode, 2)
        self.assertEqual(self.command("release-bytes", *pair, *inputs, *evidence).returncode, 2)

    def test_archived_evidence(self):
        """Tie the full comparison to one refusal and all three sets of source bytes."""
        roots = []
        pins = {}
        inventories = {}
        for package in motion.SOURCE_INVENTORIES:
            root = self.root / package
            roots.append(root)
            root.mkdir()
            source = root / "Motion.lean"
            source.write_text(package)
            pins[package] = dict(inputs={source.name: "selected"})
            inventories[package] = motion.inventory_digest({source.name: motion.digest(source)})
        evidence = [self.root / p for p in ("projection", "receipt", "summary", "diagnostics")]
        projection, receipt, summary, diagnostics = evidence
        projection.write_text(json.dumps(dict(pins=pins)))
        summary.write_text("native exit 1")
        diagnostics.write_text("strict refusal")
        stamp = motion.digest(projection)
        hashes = {"standalone.log": motion.digest(summary),
                  "standalone.err": motion.digest(diagnostics)}
        result = dict(stage="standalone", exit=1, stamp=stamp, hashes=hashes)
        receipt.write_text(json.dumps(result))
        with patch.multiple(motion, PROJECTION=stamp, SUMMARY=motion.digest(summary),
                            DIAGNOSTICS=motion.digest(diagnostics), SOURCE_INVENTORIES=inventories), \
                patch.object(motion, "release_bytes") as compare:
            motion.archived_release("archive", "candidate", roots, evidence)
            compare.assert_called_once_with("archive", "candidate", archived=True)
            compare.reset_mock()
            for file in [projection, summary, diagnostics, *(r / "Motion.lean" for r in roots)]:
                with self.subTest(file=file):
                    data = file.read_bytes()
                    file.write_bytes(data + b"!")
                    with self.assertRaises(ValueError):
                        motion.archived_release("archive", "candidate", roots, evidence)
                    file.write_bytes(data)
            for change in (dict(stage="build"), dict(exit=0), dict(exit=True), dict(stamp="other"),
                           dict(hashes={}), dict(extra="unrelated error")):
                with self.subTest(change=change):
                    receipt.write_text(json.dumps(result | change))
                    with self.assertRaises(ValueError):
                        motion.archived_release("archive", "candidate", roots, evidence)
            compare.assert_not_called()
            receipt.write_text(json.dumps(result))
            compare.side_effect = ValueError("changed inventory")
            with self.assertRaisesRegex(ValueError, "changed inventory"):
                motion.archived_release("archive", "candidate", roots, evidence)

    def test_release_bytes(self):
        """Reject matching mutations in archived and candidate raw images or motion files."""
        def fixture(folder):
            """Write each of the three inventories under a separate root."""
            out, raw, site = [self.root / folder / name for name in ("out", "raw", "site")]
            records = []
            for base in (out, raw, site):
                for p in motion.names(base != out):
                    file = base / p
                    file.parent.mkdir(exist_ok=True, parents=True)
                    file.write_bytes((base.name + p).encode())
                    if base == site:
                        records.append(dict(path=p, kind="motion", decl="moving",
                                            sha256=motion.digest(file)))
            payload = {"format": "pilean-manifest-4", "files": records}
            (site / "manifest.json").write_text(json.dumps(payload))
            return out, raw, site

        def pin(folder):
            """Compute a small synthetic inventory with the same filenames."""
            hashes = {f.relative_to(folder).as_posix(): motion.digest(f)
                      for f in folder.rglob("*") if f.is_file() and f.name != "manifest.json"}
            return motion.inventory_digest(hashes)

        archive = fixture("archive")
        candidate = fixture("candidate")
        out, raw, site = archive
        manifest = site / "manifest.json"
        records = json.loads(manifest.read_text())["files"]
        with patch.multiple(motion, STANDALONE=pin(out), RAW=pin(raw), PUBLISHED=pin(site),
                            ARCHIVE_MANIFEST=motion.digest(manifest),
                            MOTION_RECORDS=motion.record_digest(records)):
            motion.release_bytes(archive, candidate)
            staged = candidate[2] / "manifest.json"
            original = staged.read_bytes()
            with patch.object(motion, "refusal"):
                motion.archived_release(archive, candidate, (), ())
                for changed, message in (
                    (original.replace(b"manifest-4", b"manifest-9"), "require pilean-manifest-4"),
                    (original + b"\n", "staged motion manifest differs"),
                ):
                    staged.write_bytes(changed)
                    with self.assertRaisesRegex(ValueError, message):
                        motion.archived_release(archive, candidate, (), ())
                staged.write_bytes(original)
            for i, problem in enumerate(("standalone inventory", "raw inventory", "manifest hash")):
                name = next(motion.names(i != 0))
                paths = [triple[i] / name for triple in (archive, candidate)]
                data = paths[0].read_bytes()
                for file in paths:
                    file.write_bytes(data + b"\n")
                with self.assertRaisesRegex(ValueError, problem):
                    motion.release_bytes(archive, candidate)
                for file in paths:
                    file.write_bytes(data)
            manifest.write_bytes(manifest.read_bytes() + b"\n")
            with self.assertRaisesRegex(ValueError, "historical motion manifest"):
                motion.release_bytes(archive, candidate)

    def test_published(self):
        """A matching current manifest cannot authorize a byte change or a duplicate."""
        paths = list(motion.names(True))
        self.assertEqual(len(set(paths)), 815)
        hashes = {p: hashlib.sha256(p.encode()).hexdigest() for p in paths}
        records = [dict(path=p, kind="motion", decl="moving", sha256=h)
                   for p, h in hashes.items()]
        records.append(dict(path="still.svg", decl="still"))
        for record in records:
            path = self.root / record["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(record["path"].encode())
        manifest = self.root / "manifest.json"

        def save(fmt="pilean-manifest-4"):
            """Write the current inventory, including intentional mutations."""
            manifest.write_text(json.dumps({"format": fmt, "files": records}))

        save()
        self.assertIn("published motion bytes differ", self.command("published", self.root).stderr)
        lines = "".join(f"{hashes[p]}  {p}\n" for p in sorted(paths))
        expected_records = motion.record_digest(records[:-1])
        with patch.object(motion, "PUBLISHED", hashlib.sha256(lines.encode()).hexdigest()), \
                patch.object(motion, "MOTION_RECORDS", expected_records):
            motion.published(self.root)
            for fmt in ("invalid", 4, None, "pilean-manifest-3", "pilean-manifest-10"):
                save(fmt)
                with self.assertRaisesRegex(ValueError, "manifest format"):
                    motion.published(self.root)
            save()
            motion.published(self.root, archived=True)
            save("pilean-manifest-9")
            with self.assertRaisesRegex(ValueError, "require pilean-manifest-4"):
                motion.published(self.root, archived=True)
            (self.root / "still.svg").write_bytes(b"another still")
            motion.published(self.root)
            stem = "TDCSGFigures/Chord/TDCSGFigures.chordOrbit"
            key = self.root / (stem + "-key-0-dark.svg")
            extras = [stem + suffix for suffix in ("-key-99.svg", "-narrow-key-0.pdf",
                                                   "-poster.svg", ".png")]
            for module, base, _ in motion.MOTIONS:
                extras.extend((f"TDCSGFigures/{module}/{base}",
                               f"TDCSGFigures/{module}/{base.swapcase()}"))
            for name in extras:
                disguised = self.root / name
                disguised.write_bytes(key.read_bytes() + b"\n")
                records.append(dict(path=name, decl="other", sha256=motion.digest(disguised)))
                save()
                with self.assertRaisesRegex(ValueError, "extra output"):
                    motion.published(self.root)
                records.pop()
                disguised.unlink()
            for suffix in ("Note", ".Note"):
                note = stem + suffix + ".svg"
                (self.root / note).write_bytes(b"unrelated static picture")
                records.append(dict(path=note, decl="TDCSGFigures.chordOrbit" + suffix))
            save()
            motion.published(self.root)
            records[0]["decl"] = "another"
            save()
            with self.assertRaisesRegex(ValueError, "historical associations"):
                motion.published(self.root)
            records[0]["decl"] = "moving"
            records.append(records[0])
            save()
            with self.assertRaisesRegex(ValueError, "duplicate"):
                motion.published(self.root)
            records.pop()
            save()
            path = self.root / paths[0]
            extra = self.root / "extra.svg"
            path.rename(extra)
            with self.assertRaisesRegex(ValueError, "missing"):
                motion.published(self.root)
            path.write_bytes(extra.read_bytes())
            with self.assertRaisesRegex(ValueError, "extra.svg"):
                motion.published(self.root)
            records.append(dict(path="extra.svg", decl="extra", kind="motion"))
            save()
            with self.assertRaisesRegex(ValueError, "extra.svg"):
                motion.published(self.root)
            del records[-1]["kind"]
            save()
            with self.assertRaisesRegex(ValueError, "duplicate motion"):
                motion.published(self.root)
            records.pop()
            extra.unlink()
            save()
            path.write_bytes(path.read_bytes() + b"\n")
            with self.assertRaisesRegex(ValueError, "manifest hash mismatch"):
                motion.published(self.root)
            records[0]["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
            save()
            with self.assertRaisesRegex(ValueError, "published motion bytes differ"):
                motion.published(self.root)


if __name__ == "__main__":
    unittest.main()
