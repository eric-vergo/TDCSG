#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
"""Build and verify the FiveDisk site in one trusted job, from the project root."""

import argparse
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
                            stderr=None if args[-1] == "check" else subprocess.STDOUT)
    print(result.stdout, flush=True)
    result.check_returncode()
    return result.stdout.splitlines()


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
        receipts = [line for line in lines if "Replay evidence SHA-256" in line]
        if len(receipts) != 1 or not re.fullmatch(
                r"Replay evidence SHA-256: [a-f0-9]{64}", receipts[0]):
            sys.exit("Expected one replay evidence digest")
        record["sha256"] = receipts[0].split()[-1]
        verify(Path(out) / "html-multi", record)
        SITE.parent.mkdir(parents=True, exist_ok=True)
        try:
            shutil.move(str(Path(out) / "html-multi"), SITE)
            report = lake("exe", "vbp", "check")
            if not report or json.loads(report[-1]).get("ok") is not True:
                sys.exit("Blueprint check failed")
            verify(SITE, record)
            (directory / "record.json").write_text(json.dumps(record))
        except BaseException:
            shutil.rmtree(SITE, ignore_errors=True)
            raise


def main():
    """Build once or recheck the final pages just before upload."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["build", "verify"])
    parser.add_argument("directory", type=Path, help="private job directory outside the project")
    args = parser.parse_args()
    directory = args.directory.resolve()
    if directory.is_relative_to(Path.cwd()) or SITE.resolve() != Path.cwd() / SITE:
        sys.exit("Keep job files outside the project and the site inside it")
    if args.command == "build":
        build(directory)
    else:
        verify(SITE, json.loads((directory / "record.json").read_bytes()))


if __name__ == "__main__":
    main()
