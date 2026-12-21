"""Verify the released files, then run the inventory and arithmetic checks offline."""
import argparse
import hashlib
import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parent
PROOF = ROOT / "proof"
ARCHIVE_HASH = "8a2a2740e668abd386a5bef0cfc794640c262737d7b9eced02882805b1aeb060"
LIST_HASH = "0f8040e861bb11c09cb8179069d37002efb714c6efe9b5b567679b187a33d2d8"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check_tree():
    manifest = PROOF / "SHA256SUMS.txt"
    require(sha(manifest.read_bytes()) == LIST_HASH, "Incorrect proof manifest")
    files = {"SHA256SUMS.txt": LIST_HASH}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        require(name not in files, f"Duplicate path in manifest: {name}")
        files[name] = digest
    require(len(files) == 955 and sum(f.endswith(".lean") for f in files) == 939,
            "Unexpected source count")
    require(not PROOF.is_symlink(), "Symlink at proof root")
    actual = set()
    for p in PROOF.rglob("*"):
        require(not p.is_symlink(), f"Unexpected symlink: {p}")
        if p.is_file():
            name = p.relative_to(PROOF).as_posix()
            require(name in files and p.resolve().is_relative_to(PROOF), f"Unexpected file: {name}")
            require(sha(p.read_bytes()) == files[name], f"Changed file: {name}")
            actual.add(name)
    require(actual == set(files), f"Missing files: {sorted(set(files) - actual)}")
    print(f"Verified {len(files)} files under proof/.")
    return files


def check_zip(archive, files):
    require(sha(archive.read_bytes()) == ARCHIVE_HASH, "ZIP differs from the preprint SHA-256")
    with zipfile.ZipFile(archive) as z:
        require(sorted(z.namelist()) == sorted(files), "ZIP inventory mismatch")
        for name, digest in files.items():
            require(sha(z.read(name)) == digest, f"ZIP member differs: {name}")
    print("The ZIP matches the digest printed in the manuscript and every file under proof/.")


def python_check(*args):
    subprocess.run([sys.executable, "-I", "-B", "-X", "utf8", *args], cwd=PROOF, check=True)


def test_environment(base):
    driver = runpy.run_path(str(PROOF / "lean/rebuild.py"))
    modules, _ = driver["inventory"]()
    with tempfile.TemporaryDirectory(prefix="collatz-smoke-") as tmp:
        stage = Path(tmp).resolve()
        require(not stage.is_relative_to(ROOT) and not stage.is_relative_to(base),
                "Choose a temporary directory outside the repository and toolchain.")
        tools, env = driver["environment"](base, stage)
        for name in ("Collatz.Statement", "CollatzTargets", "CollatzLib.CycleShape",
                     "Seat5EffectiveSpec"):
            driver["compile_one"](name, modules[name], stage, tools["lean"], env)
            print("Lean compiled", name)
    print("Pinned environment and four-module smoke test passed.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, help="Also check the exact version 1.0 ZIP")
    p.add_argument("--base", type=Path, help="Test installed Lean and Mathlib as in proof/README.md")
    args = p.parse_args()
    files = check_tree()
    if args.archive:
        check_zip(args.archive, files)
    os.environ["GIT_OPTIONAL_LOCKS"] = "0"
    if args.base:
        test_environment(args.base.resolve())
    else:
        python_check("lean/rebuild.py")
    python_check("checks/examples.py")
    for case in ("grid", "five", "six"):
        python_check(f"checks/audit_{case}.py", "lean")
    print("Quick checks passed. For the full theorem build and Nanoda replay, see proof/README.md.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    main()
