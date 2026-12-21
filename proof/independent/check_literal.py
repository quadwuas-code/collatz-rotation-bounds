"""Check a separate restatement after building the core supplement."""
from pathlib import Path
import argparse
import os
import re
import runpy
import subprocess
import sys
import tempfile


def main():
    here = Path(__file__).resolve().parent
    package = here.parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, required=True,
                        help="Parent directory of lean-4.36.0 and mathlib4")
    parser.add_argument("--stage", type=Path, required=True,
                        help="Completed stage from lean/rebuild.py")
    args = parser.parse_args()
    base, stage = args.base.resolve(), args.stage.resolve()
    if stage.is_relative_to(base) or stage.is_relative_to(package):
        parser.error("Use the completed build directory outside the package and the toolchain.")
    if not (stage / "Elementary.olean").is_file():
        parser.error("Missing Elementary.olean. Build the main proof in the stage first.")
    built = runpy.run_path(str(package / "lean" / "rebuild.py"))
    modules, _ = built["inventory"]()
    for mod in modules:
        if not (stage / Path(*mod.split("."))).with_suffix(".olean").is_file():
            parser.error("Missing compiled module in stage: " + mod)
    os.environ["GIT_OPTIONAL_LOCKS"] = "0"
    tools, env = built["environment"](base, stage)
    with tempfile.TemporaryDirectory(dir=stage.parent, prefix="literal-") as scratch:
        env["LEAN_PATH"] = scratch + os.pathsep + env["LEAN_PATH"]
        for mod in ["RefereeBridge", "RefereeClaim"]:
            obj = Path(scratch) / (mod + ".olean")
            proc = subprocess.run(
                [tools["lean"], "-j2", "--root=.", "-o", obj, mod + ".lean"],
                cwd=here, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                encoding="utf-8", errors="replace")
            print(proc.stdout, end="")
            if (proc.returncode or not obj.is_file() or "sorryAx" in proc.stdout
                    or re.search(r"declaration uses .sorry.", proc.stdout)):
                raise SystemExit("Lean check failed for " + mod)
        report = re.findall(
            r"^'Referee\.literal_claim' depends on axioms: \[([^\]]*)\]$",
            proc.stdout, re.MULTILINE)
        if len(report) != 1 or set(report[0].split(", ")) != set(built["ALLOWED"]):
            raise SystemExit("Missing or unexpected axiom report for Referee.literal_claim")
    print("Lean checked Referee.literal_claim against the supplied stage.")
    print("The separate statement is outside the five-claim Nanoda export.")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8", line_buffering=True)
    main()
