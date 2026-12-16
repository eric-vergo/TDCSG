#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
"""Build and verify the FiveDisk site in one trusted job, from the project root."""

import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import tomllib

VERSION = "4.36.0"
BIN = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) / (
    f"toolchains/leanprover--lean4---v{VERSION}/bin")
PACKAGE = Path(".lake/packages/VersoBlueprint")
VERIFIER = PACKAGE / "scripts/check_replay_evidence.py"
SITE = Path("_out/site/html-multi")
EXPECTED = ["FiveDisk", "Comparator.FiveDisk.Challenge", "Comparator.FiveDisk.Solution",
            "FiveDisk.finite_iff"]


def digest(path):
    """Hash a build input independently of the rendered site."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def revision(root):
    """Require a clean checkout and return its commit."""
    if subprocess.check_output(["git", "status", "--porcelain"], cwd=root):
        sys.exit(f"Uncommitted files in {root}")
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()


def inputs():
    """Identify the reviewed source, verifier and toolchain for this publication."""
    manifest = Path("lake-manifest.json")
    packages = json.loads(manifest.read_bytes())["packages"]
    requires = tomllib.loads(Path("lakefile.toml").read_text())["require"]
    if not VERIFIER.is_file():
        sys.exit("Missing replay evidence verifier")
    pin = revision(PACKAGE)
    if any(
            [p["rev"] for p in rows if p["name"] == "VersoBlueprint"] != [pin]
            for rows in (packages, requires)):
        sys.exit("Need the pinned Verso Blueprint with replay evidence")
    version = subprocess.check_output([BIN / "lean", "--version"], text=True)
    if (Path("lean-toolchain").read_text().strip() != f"leanprover/lean4:v{VERSION}"
            or not version.startswith(f"Lean (version {VERSION},")):
        sys.exit("Unexpected Lean version")
    return dict(commit=revision("."), manifest=digest(manifest), blueprint=pin,
                version=VERSION, leche=digest(BIN / "con-leche"), ron=digest(BIN / "con-ron"),
                expect=EXPECTED)


def verify(site, record):
    """Compare the actual distribution and source files with the trusted job record."""
    data = record["inputs"]
    if inputs() != data:
        sys.exit("Publication inputs changed")
    subprocess.run([sys.executable, "-I", "-B", VERIFIER, site, "--project", Path.cwd(),
                    "--build", record["build"], "--sha256", record["sha256"],
                    "--lean-version", data["version"], "--con-leche", data["leche"],
                    "--con-ron", data["ron"], "--expect", *EXPECTED], check=True)


def lake(*args, **env):
    """Capture the generator's output and propagate any unsuccessful exit."""
    result = subprocess.run([BIN / "lake", *args], env={**os.environ, **env},
                            stdout=subprocess.PIPE, text=True,
                            stderr=None if args[:3] == ("exe", "vbp", "check") else subprocess.STDOUT)
    print(result.stdout, flush=True)
    result.check_returncode()
    return result.stdout


def unique_fields(pairs):
    """Reject contradictory or repeated fields in a check report."""
    fields = dict(pairs)
    if len(fields) != len(pairs):
        raise ValueError("duplicate key")
    return fields


def reject_constant(value):
    """Exclude non-JSON numbers such as NaN from the report."""
    raise ValueError(value)


def check(site):
    """Require one successful report without errors for this staged directory."""
    output = lake("exe", "vbp", "check", "--site", str(site.absolute()))
    try:
        report = json.loads(output, object_pairs_hook=unique_fields, parse_constant=reject_constant)
    except ValueError:
        sys.exit("Blueprint check failed")
    if (not isinstance(report, dict) or report.get("ok") is not True
            or report.get("errors") != []):
        sys.exit("Blueprint check failed")


def require_local_site():
    """Reject redirects in either parent or at the upload path."""
    if any(path.is_symlink() for path in (SITE, *SITE.parents)):
        sys.exit("Keep the site inside the project")


def promote(parent, relative):
    """Rename within the open parent only if the destination is still absent."""
    libc = ctypes.CDLL(None, use_errno=True)
    if sys.platform == "darwin":
        rename, exclusive = libc.renameatx_np, 0x4  # RENAME_EXCL
    elif sys.platform == "linux":
        rename, exclusive = libc.renameat2, 1  # RENAME_NOREPLACE
    else:
        sys.exit("Publication requires exclusive directory rename")
    if rename(parent, os.fsencode(relative), parent, os.fsencode(SITE.name), exclusive):
        error = ctypes.get_errno()
        raise OSError(error, os.strerror(error), SITE)


def stage(source, directory, record):
    """Copy across volumes if necessary and verify the exact tree to promote."""
    require_local_site()
    SITE.parent.mkdir(parents=True, exist_ok=True)
    parent = os.open(SITE.parent, os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        private = Path(".publication-" + secrets.token_hex(16))
        os.mkdir(private, mode=0o700, dir_fd=parent)
        try:
            relative = private / SITE.name
            candidate = SITE.parent / relative
            shutil.copytree(source, candidate, symlinks=True)
            verify(candidate, record)
            check(candidate)
            require_local_site()
            if not os.path.samestat(os.fstat(parent), SITE.parent.stat()):
                sys.exit("Publication directory changed")
            verify(candidate, record)
            receipt = directory / "record.json"
            try:
                receipt.write_text(json.dumps(record))
                promote(parent, relative)
            except BaseException:
                receipt.unlink(missing_ok=True)
                raise
        finally:
            shutil.rmtree(private, dir_fd=parent)
    finally:
        os.close(parent)


def build(directory):
    """Use a fresh directory and keep the trusted receipt digest outside the site."""
    if SITE.exists() or SITE.is_symlink():
        sys.exit("Publication requires a fresh site directory")
    directory.mkdir(mode=0o700)
    record = dict(inputs=inputs(), build=secrets.token_hex(32))
    lake("build", "ComparatorChallenge", "ComparatorSolution", "TDCSGBlueprint")
    with tempfile.TemporaryDirectory(dir=directory) as out:
        lines = lake("exe", "vbp", "build", "--output", out,
                     VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD="",
                     VERSO_BLUEPRINT_EVIDENCE_BUILD=record["build"],
                     VERSO_BLUEPRINT_PUBLICATION="1")
        receipts = [line for line in lines.splitlines() if "Replay evidence SHA-256" in line]
        if len(receipts) != 1 or not re.fullmatch(
                r"Replay evidence SHA-256: [a-f0-9]{64}", receipts[0]):
            sys.exit("Expected one replay evidence digest")
        record["sha256"] = receipts[0].split()[-1]
        verify(Path(out) / "html-multi", record)
        stage(Path(out) / "html-multi", directory, record)


def main():
    """Build once or recheck the final pages just before upload."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["build", "verify"])
    parser.add_argument("directory", type=Path, help="private job directory outside the project")
    args = parser.parse_args()
    directory = args.directory.resolve()
    require_local_site()
    if any(path.exists() and path.samefile(Path.cwd()) for path in (directory, *directory.parents)):
        sys.exit("Keep job files outside the project")
    if args.command == "build":
        build(directory)
    else:
        verify(SITE, json.loads((directory / "record.json").read_bytes()))


if __name__ == "__main__":
    main()
