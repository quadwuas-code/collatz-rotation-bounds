"""Check the extracted source package using its SHA-256 inventory."""
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
inventory = ROOT / "SHA256SUMS.txt"
names = set()
for item in inventory.read_text("utf-8").splitlines():
    row = re.fullmatch(r"([a-f0-9]{64})  ([^\\]+)", item)
    if not row:
        raise SystemExit("Malformed inventory line")
    expected, name = row.groups()
    path = ROOT / name
    if (name in names or not path.is_file() or path.is_symlink()
            or not path.resolve().is_relative_to(ROOT)):
        raise SystemExit("Missing, duplicate or unsafe file: " + name)
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit("SHA-256 mismatch: " + name)
    names.add(name)
actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*")
          if p.is_file() or p.is_symlink()}
if actual != names | {inventory.name}:
    raise SystemExit("Unexpected files. Extract the package into an empty folder.")
print(f"SHA-256 checks passed for {len(names)} files.")
print("This checks file integrity only. Verify the archive separately before use.")
