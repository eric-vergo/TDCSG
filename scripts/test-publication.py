#!/usr/bin/env python3
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)
"""Exercise the publication driver with synthetic Lake output and both Blueprint scripts."""

import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = Path(".lake/packages/VersoBlueprint")
SITE = Path("_out/site/html-multi")


def sha(data):
    """Return a receipt digest for synthetic bytes."""
    return hashlib.sha256(data).hexdigest()


def generator():
    """Stand in for the pinned Lake installation in a disposable project."""
    case = os.environ["CASE"]
    if sys.argv[1:] == ["build", "ComparatorChallenge", "ComparatorSolution", "TDCSGBlueprint"]:
        Path("_out").mkdir()
        return
    if sys.argv[1:5] == ["exe", "vbp", "check", "--site"]:
        candidate = Path(sys.argv[5])
        assert candidate.parent.parent.samefile(SITE.parent)
        assert (candidate / "replay-evidence.json").is_file()
        if case != "preview":
            assert not SITE.exists()
        if case == "corrupt":
            sys.exit("staged evidence must be checked first")
        if case == "tamper":
            (candidate / "Comparator/index.html").write_text("edited")
        if case == "swap":
            saved = candidate.parent.rename("_out/original")
            shutil.copytree(saved, candidate.parent)
            (candidate.parent / "other").write_text("keep")
        if case == "replace":
            saved = candidate.rename(candidate.with_name("saved"))
            shutil.copytree(saved, candidate)
        if case == "relocate":
            SITE.parent.rename("_out/moved")
            SITE.parent.symlink_to(Path.cwd().parent / "outside")
        if case == "late":
            SITE.mkdir()
        if case == "conflict":
            print('{"ok":false,"errors":["failed"]}')
        reports = {"negative": '{"ok":false,"errors":[]}',
                   "repeated": '{"ok":false,"ok":true,"errors":[]}',
                   "invalid": '{"ok":true,"errors":[],"value":NaN}',
                   "numeric": '{"ok":1,"errors":[]}', "partial": '{"ok":true}',
                   "errors": '{"ok":true,"errors":["failed"]}'}
        print(reports.get(case, '{"ok":true,"errors":[]}'))
        if case == "check":
            sys.exit("check process failed")
        return
    assert sys.argv[1:5] == ["exe", "vbp", "build", "--output"]
    assert os.environ["VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD"] == ""
    assert os.environ["VERSO_BLUEPRINT_PUBLICATION"] == "1"
    site = Path(sys.argv[5]) / "html-multi"
    assert not list(site.parent.iterdir())
    build = os.environ["VERSO_BLUEPRINT_EVIDENCE_BUILD"]
    theorem = "FiveDisk.finite_iff" if case != "tuple" else "FiveDisk.other"
    key = ["FiveDisk", "Comparator.FiveDisk.Challenge", "Comparator.FiveDisk.Solution", theorem]
    suffix = sha("\n".join(key).encode())
    row = dict(challenge=key[0], challengeModule=key[1], solutionModule=key[2], theorem=theorem,
               verdict="proved", solution="same", conditionsMet=True, sorryFree=True,
               axiomsPermitted=True, axiomsNotAllowed=[], axioms=[],
               permittedAxioms=["Classical.choice", "Quot.sound", "propext"],
               headline="Project-Stats/#bp-headline-" + suffix,
               index="Comparator/#bp-result-" + suffix,
               target="Comparator/FiveDisk/#bp-result-" + suffix,
               href="Comparator/FiveDisk/#challenge-file")
    pages = []
    for path in ["Project-Stats/", "Comparator/", "Comparator/FiveDisk/"]:
        (site / path).mkdir(parents=True)
        (site / path / "index.html").write_text(path)
        pages.append(dict(path=path, sha256=sha(path.encode())))
    checks = [dict(name=name, sha256=sha(name.encode()), version="4.36.0", answer="accepted",
                   declarations=1, exportKey="a"*64) for name in ["con-leche", "con-ron"]]
    if case == "binary":
        checks[1]["sha256"] = sha(b"other")
    files = dict(name="FiveDisk", challenge=sha(b"challenge"), solution=sha(b"solution"),
                 config=sha(b"config"))
    receipt = dict(schema=1, build="0"*64 if case == "stale" else build,
                   recorded=case == "reused", reproducible=False, sources="as-built",
                   outcome="accepted", exportBytes=1, records=1, constants=1, exportKey="a"*64,
                   checkers=checks, comparisons=[row], declarations=[theorem],
                   inputs=[files], pages=pages)
    data = json.dumps(receipt).encode()
    (site / "replay-evidence.json").write_bytes(data)
    if case != "missing":
        print("Replay evidence SHA-256:", sha(b"wrong" if case == "digest" else data))
    if case == "duplicate":
        print("Replay evidence SHA-256:", sha(data))
    if case == "preview":
        SITE.mkdir(parents=True)
        (SITE / "preview").write_text("keep")
    if case == "redirect":
        Path("_out/site").symlink_to(Path.cwd().parent / "outside")
    if case == "build":
        sys.exit("generator failed")


def commit(path):
    """Make a clean synthetic checkout without relying on a configured Git identity."""
    def git(*args):
        """Run one local command in the synthetic repository."""
        return subprocess.check_output(["git", *args], cwd=path, text=True).strip()
    git("init", "-q")
    git("add", ".")
    git("-c", "user.name=Fixture", "-c", "user.email=test@example.org", "commit", "-qm", "Fixture")
    return git("rev-parse", "HEAD")


def transfer_fault():
    """Inject damage after the real copy and before validation in the driver."""
    copy = shutil.copytree

    def damaged(source, target, *args, **kwargs):
        """Change one transferred page or simulate a failed transfer."""
        result = copy(source, target, *args, **kwargs)
        if Path(target).name == SITE.name:
            if os.environ["CASE"] == "interrupted":
                raise OSError("copy failed")
            (Path(target) / "Comparator/index.html").write_text("edited")
        return result

    shutil.copytree = damaged
    runpy.run_path(str(ROOT / "scripts/publication.py"), run_name="__main__")


def test(work, verifier):
    """Require the actual verifier to accept a fresh job and reject each mutation."""
    os.environ.update(ELAN_HOME=str(work / "elan"), VERSO_BLUEPRINT_KERNEL_REPLAY_RECORD="old")
    bin_dir = work / "elan/toolchains/leanprover--lean4---v4.36.0/bin"
    bin_dir.mkdir(parents=True)
    for name in ["con-leche", "con-ron"]:
        (bin_dir / name).write_text(name)
    (bin_dir / "lean").write_text('#!/bin/sh\necho "Lean (version 4.36.0, fixture)"\n')
    (bin_dir / "lean").chmod(0o700)
    shutil.copy(__file__, bin_dir / "lake")
    (bin_dir / "lake").chmod(0o700)
    project = work / "project"
    project.mkdir()
    os.chdir(project)
    (PACKAGE / "scripts").mkdir(parents=True)
    checker = PACKAGE / "scripts/check_replay_evidence.py"
    shutil.copy(verifier, checker)
    promoter = checker.with_name("promote_site.py")
    shutil.copy(verifier.with_name(promoter.name), promoter)
    pin = commit(PACKAGE)
    Path(".gitignore").write_text("/.lake/\n/_out/\n")
    Path("lakefile.toml").write_text(f'[[require]]\nname="VersoBlueprint"\nrev="{pin}"\n')
    Path("lake-manifest.json").write_text(json.dumps(
        {"packages": [{"name": "VersoBlueprint", "rev": pin}]}))
    shutil.copy(ROOT / "lean-toolchain", ".")
    folder = Path("Comparator/FiveDisk")
    folder.mkdir(parents=True)
    (folder / "Challenge.lean").write_text("challenge")
    (folder / "Solution.lean").write_text("solution")
    (folder / "comparator.json").write_text("config")
    commit(project)

    def run(case, error=None, command="build"):
        """Check both exit status and failure reason."""
        driver = __file__ if case in ("corrupt", "interrupted") else ROOT / "scripts/publication.py"
        result = subprocess.run([sys.executable, "-I", "-B", driver,
                                 command, work / case], env={**os.environ, "CASE": case},
                                capture_output=True, text=True)
        if error:
            assert result.returncode and error in result.stderr + result.stdout, result
            if command == "build":
                assert not (work / case / "record.json").exists()
                stages = list(SITE.parent.glob(".publication-*"))
                if case == "swap":
                    assert len(stages) == 1 and (stages[0] / "other").read_text() == "keep"
                else:
                    assert not stages
                if case in ("existing", "preview"):
                    assert (SITE / "preview").read_text() == "keep"
                    assert list(SITE.iterdir()) == [SITE / "preview"]
                elif case == "late":
                    assert SITE.is_dir() and not list(SITE.iterdir())
                else:
                    assert not SITE.exists()
        else:
            assert not result.returncode, result

    if (work / "PROJECT").exists() and (work / "PROJECT").samefile(project):
        run("PROJECT/job", "Keep job files outside")
        assert not Path("job").exists()
    (work / "outside").mkdir()
    Path("_out").symlink_to(work / "outside")
    run("linked", "Keep the site inside")
    Path("_out").unlink()
    SITE.mkdir(parents=True)
    (SITE / "preview").write_text("keep")
    run("existing", "fresh site directory")
    shutil.rmtree("_out")
    checker.unlink()
    run("unsupported", "Missing replay evidence verifier")
    shutil.copy(verifier, checker)
    promoter.unlink()
    run("no-promoter", "Missing site promotion helper")
    shutil.copy(verifier.with_name(promoter.name), promoter)
    for case, error in [("missing", "Expected one"), ("duplicate", "Expected one"),
                        ("build", "generator failed"), ("negative", "Blueprint check failed"),
                        ("check", "check process failed"), ("stale", "wrong build"),
                        ("digest", "digest mismatch"), ("reused", "expected a fresh replay"),
                        ("binary", "missing acceptance"), ("tuple", "unexpected or duplicate")]:
        run(case, error)
        shutil.rmtree("_out")
    for case in ["repeated", "conflict", "numeric", "errors", "partial", "invalid"]:
        run(case, "Blueprint check failed")
        shutil.rmtree("_out")
    for case, error in [("preview", "File exists"), ("late", "File exists"),
                        ("redirect", "Keep the site inside"), ("relocate", "Keep the site inside"),
                        ("corrupt", "page changed"), ("replace", "directories changed"),
                        ("swap", "directories changed"),
                        ("tamper", "page changed"), ("interrupted", "copy failed")]:
        run(case, error)
        if case == "relocate":
            assert not list(Path("_out/moved").iterdir())
        shutil.rmtree("_out")
    assert not list((work / "outside").iterdir())
    run("first")
    run("first", command="verify")
    for path in [folder / "Challenge.lean", folder / "comparator.json",
                 SITE / "Project-Stats/index.html", SITE / "Comparator/index.html",
                 SITE / "Comparator/FiveDisk/index.html"]:
        saved = path.read_bytes()
        path.write_text("edited")
        run("first", "page changed" if SITE in path.parents else "Uncommitted files", "verify")
        path.write_bytes(saved)
    shutil.rmtree("_out")
    run("second")
    assert (json.loads((work / "first/record.json").read_bytes())["build"]
            != json.loads((work / "second/record.json").read_bytes())["build"])
    run("first", "digest mismatch", "verify")


if __name__ == "__main__":
    if Path(__file__).name == "lake":
        generator()
    elif os.environ.get("CASE") in ("corrupt", "interrupted") and sys.argv[1:2] == ["build"]:
        transfer_fault()
    else:
        verifier = Path(sys.argv[1]).resolve() if sys.argv[1:] else (
            ROOT / PACKAGE / "scripts/check_replay_evidence.py")
        with tempfile.TemporaryDirectory() as directory:
            test(Path(directory).resolve(), verifier)
        print("Publication checks passed")
