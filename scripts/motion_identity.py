# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, OpenAI GPT-6.3 Astra
"""Check animation bytes and historical associations. No current proof status is inferred."""

import argparse
import hashlib
import json
import sys
from pathlib import Path

# TDCSG Pages, 747b80e6acf17aa22c69e87e6f72fa33e91ef378. See inventory_digest.
PUBLISHED = "f7b2173b231f7ff6c036e36451507821b18401d0d97c42d4e8fb7ca65f40fea2"

# Independent render at that same revision, including the site's dark key images.
STANDALONE = "1b2dbdcaf73d17d094258863b0f7a430bef0d19016aba0ff47e0e88ae4e91feb"
RAW = "9d4c339b85650a398b14ecc72fa54d596b4a7337561c0bab4a052d3366b7d1b8"
ARCHIVE_MANIFEST = "7a8c97cb69ecaaec44d56cb6342d25f0783a966409055fe767986ebba33eded9"
MOTION_RECORDS = "fb37b3ac4ebab4fe50d54a1738d38be6e34ac6499000b4855bafd2fa1662219d"

# The strict exporter refused the three narrow word loops and narrow terminal crossing.
# Pin the complete transcript, including the other twelve summaries and the native exit.
PROJECTION = "cdf2db069fb6535b2405af020f042d3bc4f03f3da344b64cb5adc1365515a4f2"
SUMMARY = "1ae90be0222efeb807e0c2713c767961742f3f5d8a005e08c15ef75cec2380b7"
DIAGNOSTICS = "ae7235162e87dda5193f0e5836f94a3185f21a1a8af0a9233ae60ee974275fb7"
SOURCE_INVENTORIES = {
    "TDCSG": "cb6d9b59a12b4faffbfbd2f54d00e9161b5ccc3a015cabbb5879262fe0d6c81d",
    "PILean": "5fc34c2ca819ec3005a88a38cda2fb308a0e7c6ed4fa92207673b09f93ea8bc0",
    "LeAnTeX": "3686785d541935eb4209df2c8b58031186959869ea999bbe12304842bdf89eee",
}

# The archive and the PILean writer. Recognizing a label does not validate its schema.
MANIFEST_FORMATS = ("pilean-manifest-4", "pilean-manifest-9")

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


def site_stem(module, stem):
    """Return the registered motion stem in its PILean module directory."""
    return f"TDCSGFigures/{module}/{stem}"


def names(published):
    """Enumerate both renditions, with shared contact sheets and posters on the site."""
    for module, stem, keys in MOTIONS:
        base = site_stem(module, stem) if published else stem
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


def record_digest(records):
    """Bind each path to its complete historical source, motion, format and hash record."""
    ordered = sorted(records, key=lambda row: row["path"])
    encoded = json.dumps(ordered, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return hashlib.sha256(encoded.encode()).hexdigest()


def published(root, *, archived=False):
    """Check the entire figure directory against its manifest, pinning only motion bytes."""
    paths = {p.relative_to(root).as_posix() for p in files(root)}
    paths.remove("manifest.json")
    data = (root / "manifest.json").read_bytes()
    manifest = json.loads(data, object_pairs_hook=unique)
    if (not isinstance(manifest, dict) or set(manifest) != {"format", "files"}
            or manifest["format"] not in MANIFEST_FORMATS or not isinstance(manifest["files"], list)):
        raise ValueError("unsupported PILean manifest format")
    records = manifest["files"]
    entries = {r["path"]: r for r in records}
    if len(entries) != len(records):
        raise ValueError("duplicate manifest path")
    require_names(paths, set(entries))
    motions = {p for p, r in entries.items() if r.get("kind") == "motion"}
    require_names(motions, set(names(True)))
    if archived:
        if manifest["format"] != "pilean-manifest-4":
            raise ValueError("archived motion records require pilean-manifest-4")
        if paths == motions and hashlib.sha256(data).hexdigest() != ARCHIVE_MANIFEST:
            raise ValueError("staged motion manifest differs")
    motion_decls = {entries[p]["decl"] for p in motions}
    # Reserve outputs even when an extra key is relabeled as a different declaration.
    stems = {site_stem(module, stem).casefold() for module, stem, _ in MOTIONS}
    variants = tuple(stem + "-" for stem in stems)
    for p in paths - motions:
        path = p.casefold()
        if (path in stems or path.startswith(variants)
                or path.removesuffix(Path(path).suffix) in stems
                or entries[p]["decl"] in motion_decls):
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
    if record_digest(entries[p] for p in motions) != MOTION_RECORDS:
        raise ValueError("motion records differ from their historical associations")
    print(f"{len(motions)} published motion files and historical records match {actual}")


def require_independent(candidate, reference):
    """Refuse aliases and linked files in the protected inputs."""
    if candidate.samefile(reference):
        raise ValueError(f"shared reference file: {candidate}")
    for path in (candidate, reference):
        if path.stat().st_nlink != 1:
            raise ValueError(f"linked motion file: {path}")


def compare(candidate, reference, paths, label, expected):
    """Require distinct inputs and match each byte inventory to the same immutable digest."""
    for folder in (candidate, reference):
        require_names({p.relative_to(folder).as_posix() for p in files(folder)}, paths)
    hashes = {}
    for p in sorted(paths):
        require_independent(candidate / p, reference / p)
        hashes[p] = digest(candidate / p)
        if hashes[p] != digest(reference / p):
            raise ValueError(f"{label} bytes differ: {p}")
    actual = inventory_digest(hashes)
    if actual != expected:
        raise ValueError(f"{label} inventory differs from historical bytes: {actual}")
    print(f"{len(paths)} {label} files match {actual}")


def standalone(root, reference=None):
    """Check MotionOut separately. A local browser run can check structure alone."""
    paths = set(names(False))
    if reference is not None:
        compare(root, reference, paths, "standalone", STANDALONE)
        return
    require_names({p.relative_to(root).as_posix() for p in files(root)}, paths)
    for p in paths:
        if not (root / p).stat().st_size:
            raise ValueError(f"empty file: {p}")
    print(f"{len(paths)} standalone files, structure only. No byte comparison.")


def release_bytes(archive, candidate, *, archived=False):
    """Require the original archive, current raw and standalone files, and final site files."""
    original_out, original_raw, original_site = archive
    out, raw, site = candidate
    standalone(out, original_out)
    compare(raw, original_raw, set(names(True)), "raw", RAW)
    published(original_site)
    if digest(original_site / "manifest.json") != ARCHIVE_MANIFEST:
        raise ValueError("historical motion manifest differs")
    published(site, archived=archived)
    for p in ["manifest.json", *names(True)]:
        require_independent(site / p, original_site / p)
    print("Release animation bytes match. Current renderer and proof evidence remain separate.")


def regular(path):
    """Reject aliases and special files before reading a source or evidence file."""
    if path.is_symlink() or not path.is_file() or path.stat().st_nlink != 1:
        raise ValueError(f"expected an independent regular file: {path}")
    return path


def refusal(inputs, evidence):
    """Require the exact scoped source inventory and the complete strict refusal."""
    projection, receipt, summary, diagnostics = map(regular, evidence)
    data = projection.read_bytes()
    if hashlib.sha256(data).hexdigest() != PROJECTION:
        raise ValueError("motion projection differs")
    if digest(summary) != SUMMARY or digest(diagnostics) != DIAGNOSTICS:
        raise ValueError("motion transcript differs")
    expected = dict(stage="standalone", exit=1, stamp=PROJECTION,
                    hashes={"standalone.log": SUMMARY, "standalone.err": DIAGNOSTICS})
    result = json.loads(receipt.read_bytes(), object_pairs_hook=unique)
    if result != expected or type(result["exit"]) is not int:
        raise ValueError("expected the recorded strict refusal")
    pins = json.loads(data, object_pairs_hook=unique)["pins"]
    for (package, expected_hash), root in zip(SOURCE_INVENTORIES.items(), inputs, strict=True):
        hashes = {}
        for name in pins[package]["inputs"]:
            path = root / name
            if root.is_symlink() or any(p.is_symlink() for p in path.parents if root in p.parents):
                raise ValueError(f"symbolic link in {package}: {name}")
            hashes[name] = digest(regular(path))
        if inventory_digest(hashes) != expected_hash:
            raise ValueError(f"motion inputs differ: {package}")


def archived_release(archive, candidate, inputs, evidence):
    """Check the archived originals while retaining the strict exporter's failure."""
    refusal(inputs, evidence)
    release_bytes(archive, candidate, archived=True)
    print("Archived animations only. Strict export failed with 39 narrow-layout errors.")


def directory(value):
    """An omitted directory must never become a reference to the working directory."""
    if not value.strip() or value.lstrip().startswith("-"):
        raise argparse.ArgumentTypeError("expected a directory")
    return Path(value)


def main():
    """Run one strict comparison without importing the browser or generating files."""
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    modes = parser.add_subparsers(required=True, dest="mode")
    modes.add_parser("published").add_argument("figures", type=directory)
    out = modes.add_parser("standalone")
    out.add_argument("candidate", type=directory)
    out.add_argument("reference", type=directory)
    for mode in ("release-bytes", "archived-release"):
        release = modes.add_parser(mode, allow_abbrev=False, add_help=False)
        for name in ("--archive", "--candidate"):
            release.add_argument(name, required=True, nargs=3, action="append", type=directory,
                                 metavar=("STANDALONE", "RAW", "FIGURES"))
        if mode == "archived-release":
            release.add_argument("--inputs", required=True, nargs=3, action="append",
                                 type=directory, metavar=("TDCSG", "PILEAN", "LEANTEX"))
            release.add_argument("--evidence", required=True, nargs=4, action="append",
                                 type=directory, metavar=("PROJECTION", "RECEIPT", "STDOUT", "STDERR"))
    args = parser.parse_args()
    try:
        if args.mode == "published":
            published(args.figures)
        elif args.mode == "standalone":
            standalone(args.candidate, args.reference)
        else:
            if len(args.archive) != 1 or len(args.candidate) != 1:
                parser.error("supply each set of directories exactly once")
            if args.mode == "archived-release":
                if len(args.inputs) != 1 or len(args.evidence) != 1:
                    parser.error("supply inputs and evidence exactly once")
                archived_release(args.archive[0], args.candidate[0], args.inputs[0], args.evidence[0])
            else:
                release_bytes(args.archive[0], args.candidate[0])
    except (ValueError, KeyError, TypeError, OSError) as e:
        sys.exit(f"motion comparison failed: {e}")


if __name__ == "__main__":
    main()
