# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI GPT-6.3 Astra
"""Compare the published motion files or a standalone MotionOut directory byte for byte."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

# TDCSG Pages, 747b80e6acf17aa22c69e87e6f72fa33e91ef378. See inventory_digest.
PUBLISHED = "f7b2173b231f7ff6c036e36451507821b18401d0d97c42d4e8fb7ca65f40fea2"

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
    """Enumerate both renditions, with shared contact sheets and posters on the site."""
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


def inventory_digest(hashes):
    """SHA-256 of UTF-8 sha256sum lines in relative path order, with LF after each."""
    lines = (f"{hashes[path]}  {path}\n" for path in sorted(hashes))
    return hashlib.sha256("".join(lines).encode()).hexdigest()


def files(root):
    """List regular files without following symbolic links or suppressing listing errors."""
    if root.is_symlink():
        raise ValueError(f"symbolic link: {root}")
    for child in root.iterdir():
        if child.is_symlink():
            raise ValueError(f"symbolic link: {child}")
        if child.is_dir():
            yield from files(child)
        elif child.is_file():
            yield child
        else:
            raise ValueError(f"not a regular file: {child}")


def require_names(actual, expected):
    """Fail on a missing or unexpected path, including case changes."""
    if actual != expected:
        missing, extra = sorted(expected - actual)[:3], sorted(actual - expected)[:3]
        raise ValueError(f"missing {missing}, extra {extra}")


def digest(path):
    """Hash every byte, including metadata. Empty files are never valid outputs."""
    if not path.stat().st_size:
        raise ValueError(f"empty file: {path}")
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def unique(pairs):
    """Reject ambiguous fields in the manifest."""
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate manifest field")
    return obj


def published(root):
    """Check the entire figure directory against its manifest, pinning only motion bytes."""
    paths = {p.relative_to(root).as_posix() for p in files(root)}
    paths.remove("manifest.json")
    records = json.loads((root / "manifest.json").read_bytes(), object_pairs_hook=unique)["files"]
    entries = {r["path"]: r for r in records}
    if len(entries) != len(records):
        raise ValueError("duplicate manifest path")
    require_names(paths, set(entries))
    motions = {p for p, r in entries.items() if r.get("kind") == "motion"}
    require_names(motions, set(names(True)))
    motion_decls = {entries[p]["decl"] for p in motions}
    for p in paths - motions:
        if entries[p]["decl"] in motion_decls:
            raise ValueError(f"extra output of a motion: {p}")
    hashes = {}
    for p in sorted(motions):
        hashes[p] = digest(root / p)
        if hashes[p] != entries[p]["sha256"]:
            raise ValueError(f"manifest hash mismatch: {p}")
    motion_hashes = set(hashes.values())
    for p in paths - motions:
        if digest(root / p) in motion_hashes:
            raise ValueError(f"duplicate motion bytes: {p}")
    actual = inventory_digest(hashes)
    if actual != PUBLISHED:
        raise ValueError(f"published motion bytes differ: {actual}")
    print(f"{len(motions)} published motion files match {actual}")


def standalone(root, reference=None):
    """Check MotionOut separately. A local browser run can check structure alone."""
    paths = set(names(False))
    for folder in ([root, reference] if reference else [root]):
        require_names({p.relative_to(folder).as_posix() for p in files(folder)}, paths)
    for p in sorted(paths):
        candidate = root / p
        if reference:
            source = reference / p
            if candidate.samefile(source):
                raise ValueError(f"shared reference file: {p}")
            if digest(candidate) != digest(source):
                raise ValueError(f"standalone bytes differ: {p}")
        elif not candidate.stat().st_size:
            raise ValueError(f"empty file: {p}")
    if reference:
        print(f"{len(paths)} standalone files match the supplied reference")
    else:
        print(f"{len(paths)} standalone files, structure only. No byte comparison.")


def main():
    """Run one strict comparison without importing the browser or generating files."""
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(required=True, dest="mode")
    modes.add_parser("published").add_argument("figures", type=Path)
    out = modes.add_parser("standalone")
    out.add_argument("candidate", type=Path)
    out.add_argument("reference", type=Path)
    args = parser.parse_args()
    try:
        if args.mode == "published":
            published(args.figures)
        else:
            standalone(args.candidate, args.reference)
    except (ValueError, KeyError, TypeError, OSError) as e:
        sys.exit(f"motion comparison failed: {e}")


if __name__ == "__main__":
    main()
