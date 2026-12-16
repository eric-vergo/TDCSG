#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI GPT-6.3 Astra, Claude Opus 5.5
"""Compare the bytes of the animations with pinned SHA-256 inventories.

    motion_identity.py archive DIR      the archive, `blueprint/animations/published`
    motion_identity.py site SITE        a built site (`html-multi`), at the published addresses
    motion_identity.py standalone DIR   the output of `lake exe tdcsg-motion-out DIR`

See `scripts/motion-identity.md`. A match says that the files are the archived ones, nothing about
the figures, the theorems or the layout checks."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

# The 815 animation files and the manifest of the site built at this commit.
REVISION = "747b80e6acf17aa22c69e87e6f72fa33e91ef378"
PUBLISHED = "f7b2173b231f7ff6c036e36451507821b18401d0d97c42d4e8fb7ca65f40fea2"
MANIFEST = "7a8c97cb69ecaaec44d56cb6342d25f0783a966409055fe767986ebba33eded9"
# The 325 files of the same animations for the browser checks, without source records.
STANDALONE = "1b2dbdcaf73d17d094258863b0f7a430bef0d19016aba0ff47e0e88ae4e91feb"

FIGURES = Path("-verso-data/pilean-figures")
SITE_MANIFEST = "archived-animations.json"

# Module, file stem and key count. MotionOut uses the same stems in a flat directory.
MOTIONS = (
    ("Chord", "TDCSGFigures.wordLoop1", 6),
    ("Chord", "TDCSGFigures.wordLoop2", 6),
    ("Chord", "TDCSGFigures.wordLoop3", 7),
    ("FramePairMotion", "TDCSGFigures.Lift.framePair", 11),
    ("Compound", "TDCSGFigures.extensionJump", 3),
    ("Compound", "TDCSGFigures.disjointDisks", 4),
    ("TwoDisks", "TDCSGFigures.generatorStep", 3),
    ("TwoDisks", "TDCSGFigures.wordSteps", 5),
    ("ProofDiagrams", "TDCSGFigures.exchangedIntervals", 5),
    ("Chord", "TDCSGFigures.chordOrbit", 14),
    ("Confinement", "walkToLeaf", 17),
    ("OrbitLoop", "TDCSGFigures.orbitRadius", 6),
    ("Lens", "lensRadius", 6),
    ("Levels", "terminalCrossing", 6),
    ("Confinement", "componentOfZero", 7),
    ("Levels", "levelWinding", 23),
)


def names(published):
    """The files of both renditions, with the shared contact sheets and posters on the site."""
    for module, stem, keys in MOTIONS:
        base = f"TDCSGFigures/{module}/{stem}" if published else stem
        if published:
            for suffix in ("-keys.svg", "-keys.png", "-keys.pdf", "-poster.png", "-poster.pdf"):
                yield base + suffix
        narrow = stem not in ("walkToLeaf", "TDCSGFigures.orbitRadius")
        for name in ([base, base + "-narrow"] if narrow else [base]):
            yield name + ".svg"
            if published:
                for k in range(keys):
                    for suffix in (".svg", "-dark.svg", ".png"):
                        yield f"{name}-key-{k}{suffix}"
            else:
                yield name + ".json"
                yield name + "-poster.png"
                for k in range(keys):
                    yield f"{name}-key{k}.svg"


def digest(path):
    """The SHA-256 of a regular file."""
    if path.is_symlink() or not path.is_file():
        raise ValueError(f"not a regular file: {path}")
    return hashlib.sha256(path.read_bytes()).hexdigest()


def files(root):
    """The paths of everything below `root` that is not a folder."""
    return {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_symlink() or not p.is_dir()}


def require_names(actual, expected):
    """Fail on a missing or unexpected path, including case changes."""
    if actual != expected:
        missing, extra = sorted(expected - actual)[:3], sorted(actual - expected)[:3]
        raise ValueError(f"missing {missing}, extra {extra}")


def require_inventory(root, paths, expected, what):
    """The SHA-256 of `sha256sum` lines in path order must be the pinned one."""
    lines = "".join(f"{digest(root / p)}  {p}\n" for p in sorted(paths))
    actual = hashlib.sha256(lines.encode()).hexdigest()
    if actual != expected:
        raise ValueError(f"the {what} differ from the archived bytes: {actual}")
    print(f"{len(paths)} {what} match {actual}")


def archive(root):
    """The archive holds exactly the published animation files and their manifest."""
    paths = set(names(True))
    require_names(files(root), paths | {"manifest.json"})
    if digest(root / "manifest.json") != MANIFEST:
        raise ValueError("the manifest of the archive differs")
    require_inventory(root, paths, PUBLISHED, "archived animation files")


def site(root):
    """The site serves the archived files at their published addresses, beside the figures that
    its own manifest lists, and publishes the manifest of the archive."""
    figures, paths = root / FIGURES, set(names(True))
    listed = [f["path"] for f in json.loads((figures / "manifest.json").read_bytes())["files"]]
    if paths & set(listed):
        raise ValueError("the manifest of the rendered figures lists an archived file")
    require_names(files(figures), paths | set(listed) | {"manifest.json"})
    if digest(root / SITE_MANIFEST) != MANIFEST:
        raise ValueError("the site does not publish the manifest of the archive")
    require_inventory(figures, paths, PUBLISHED, "animation files of the site")


def standalone(root):
    """The files for the browser checks are those of the archived animations."""
    paths = set(names(False))
    require_names(files(root), paths)
    require_inventory(root, paths, STANDALONE, "standalone animation files")


def main():
    """Run one comparison."""
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("what", choices=["archive", "site", "standalone"])
    parser.add_argument("folder", type=Path)
    args = parser.parse_args()
    try:
        {"archive": archive, "site": site, "standalone": standalone}[args.what](args.folder)
    except (ValueError, KeyError, TypeError, OSError) as e:
        sys.exit(f"animation comparison failed: {e}")


if __name__ == "__main__":
    main()
