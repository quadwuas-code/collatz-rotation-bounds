"""Replay the six-mismatch certificates with Python 3.9+ and its standard library.

Run python audit_six.py [path-to-lean-root]. Only the 24 SixAllSet files and
SixAllCases.lean are read. The parser expects the supplied generated syntax.
It checks coverage, branch permissions, and integer linear identities directly.
The row formulas below are an independent transcription of SixAtlas.lean.
This does not type-check Lean, prove those hypotheses for actual cycles, or
verify the subsequent conversion to integer tuples.
"""

import argparse
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import re
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


@dataclass(frozen=True)
class Form:
    """Signed coefficients and the sum of absolute weights before cancellation."""

    coeff: tuple
    mass: int

    def __add__(self, other):
        return Form(tuple(a + b for a, b in zip(self.coeff, other.coeff)),
                    self.mass + other.mass)

    def __sub__(self, other):
        return Form(tuple(a - b for a, b in zip(self.coeff, other.coeff)),
                    self.mass + other.mass)

    def __rmul__(self, weight):
        return Form(tuple(weight * a for a in self.coeff), abs(weight) * self.mass)


ZERO = Form((0,) * 33, 0)
ATOMS = [Form(tuple(int(i == j) for j in range(33)), 1) for i in range(33)]
L, E, R, J = ATOMS[:6], ATOMS[6:12], ATOMS[12:18], ATOMS[18:24]
X, Y, ETA = ATOMS[24:27]
G = ATOMS[27:]
PERIOD = sum(L, ZERO)
F = [a + b for a, b in zip(L, E)]
SIDES = (0, 1)


def make_rows(bits, tau):
    """Construct the 532 distinct row slots in SixApplyCodec.codeRow order."""
    def pay(t, i):
        return J[i] if bits[i] == t else ZERO

    phase = [[X], [Y]]
    for t in SIDES:
        for i in range(6):
            phase[t].append(phase[t][i] + R[i] - F[i] - pay(t, i))

    def charge(i, t, split):
        r = phase[t][(i + 1) % 6] + ETA
        return 2 * r if split else J[i] + r

    def residual(i, t, split):
        r = J[i] + phase[t][(i + 1) % 6]
        return r if split else r - ETA

    rows = ATOMS + [PERIOD - 1048576 * ETA, E[0] + ETA - X, E[tau] + ETA - phase[1][tau]]
    for p in phase:
        rows.extend([p[0] - p[6], p[6] - p[0] + ETA])
    for i in range(6):
        rows.extend([12 * R[i] - 19 * L[i], 27 * L[i] - 17 * R[i],
                     phase[0][i] + ETA, phase[1][i] + ETA])

    require(len(rows) == 64, "wrong core row count")
    for i in range(6):
        j = (i + 1) % 6
        for v, u in product(SIDES, repeat=2):
            cost = G[i] + G[j] + charge(i, v, u)
            terms = [R[i] + G[i], pay(1 - v, i) + F[j] + G[j], J[i] + phase[v][j]]
            rows.extend(1000 * (cost - m) + PERIOD for m in terms[:2 + u])

    require(len(rows) == 124, "wrong one-panel row count")
    for i in range(6):
        rows.extend(phase[t][i] + ETA - G[i] - F[i] for t in SIDES)
    for i in range(6):
        rows.extend([ETA - L[i], L[i] - ETA])

    require(len(rows) == 148, "wrong branch fact count")
    for i in range(6):
        j, k = (i + 1) % 6, (i + 2) % 6
        for v, w, u, z in product(SIDES, repeat=4):
            f = pay(1 - v, i) + F[j]
            g = pay(1 - w, j) + F[k]
            cost = G[i] + G[k] + charge(i, v, u) + charge(j, w, z)
            terms = [R[i] + R[j] + G[i], R[j] + residual(i, v, u),
                     f + residual(j, w, z), f + g + G[k]]
            rows.extend(1000 * (cost - m) + PERIOD for m in terms)
    require(len(rows) == 532, "wrong two-panel row count")
    return rows


@dataclass
class Counts:
    trees: int = 0
    direction: int = 0
    length: int = 0
    leaves: int = 0
    entries: int = 0
    joined_trees: int = 0
    joined_leaves: int = 0
    joined_rows: int = 0
    max_depth: int = 0
    max_mass: int = 0


SPLIT = re.compile(r"\(\.split \(\.(dir|time) ([0-5])\) ")
LEAF = re.compile(r"\(packed (\d+) (\d+) (0x[0-9a-f]+)\)")


def replay(tree, rows, counts):
    def walk(pos, path):
        m = SPLIT.match(tree, pos)
        if m:
            kind, site = m.groups()
            if kind == "dir":
                counts.direction += 1
                fact = 124 + 2 * int(site)
            else:
                counts.length += 1
                fact = 136 + 2 * int(site)
            # Each of the two alternatives is sufficient, including ties.
            left = walk(m.end(), path + (fact,))
            require(tree[left:left + 1] == " ", "expected second subtree")
            right = walk(left + 1, path + (fact + 1,))
            require(tree[right:right + 1] == ")", "unterminated split")
            return right + 1

        m = LEAF.match(tree, pos)
        require(m, f"invalid tree at character {pos}")
        den, width, packed = (int(q, 0) for q in m.groups())
        require(den > 0, f"nonpositive period multiplier on {path}")
        require(0 < width <= (packed.bit_length() + 69) // 70, "invalid leaf width")
        expr = den * PERIOD
        joined = 0
        for _ in range(width):
            packed, digit = divmod(packed, 1 << 70)
            weight, q = divmod(digit, 1024)
            # The supplied file uses only positive weights and canonical codes.
            require(weight > 0 and q < len(rows), f"noncanonical entry on {path}")
            if 124 <= q < 148:
                require(q in path, f"missing branch assumption {q} on {path}")
            if q >= 148:
                i = (q - 148) // 64
                guard = 137 + 2 * ((i + 1) % 6)
                require(guard in path, f"joined row {q} lacks guard {guard} on {path}")
                joined += 1
            expr = expr + weight * rows[q]
        require(packed == 0, "unused high bits")
        require(expr.mass < 2 ** 96, f"radix mass bound exceeded on {path}")
        require(expr.coeff == ZERO.coeff, f"nonzero sum on {path} gives {expr.coeff}")
        counts.leaves += 1
        counts.entries += width
        counts.joined_leaves += int(joined > 0)
        counts.joined_rows += joined
        counts.max_depth = max(counts.max_depth, len(path))
        counts.max_mass = max(counts.max_mass, expr.mass)
        return m.end()

    start = counts.joined_rows
    require(walk(0, ()) == len(tree), "trailing unparsed text")
    counts.joined_trees += int(counts.joined_rows > start)
    counts.trees += 1


def audit(lib):
    dispatch = (lib / "SixAllCases.lean").read_text(encoding="utf-8-sig").splitlines()
    imports = [f"import CollatzLib.SixAllSet{i:02}" for i in range(24)]
    require(dispatch[:24] == imports, "unexpected SixAllCases imports")
    split = " <;> ".join([f"rcases {v} with rfl|rfl" for v in
                          ("a1", "b01", "c1", "d01", "e1", "f1")] + ["interval_cases tau"])
    require(split in [line.strip() for line in dispatch], "missing six-bit and tau split")
    calls = [line.strip() for line in dispatch if "exact rc" in line]
    require(calls == [f"· exact rc{i:03} d b ns" for i in range(384)], "unexpected dispatch")

    ns = "CollatzLib.CycleShape.FiveRuns.SixPrice.Radix"
    counts = Counts()
    for group in range(24):
        file = lib / f"SixAllSet{group:02}.lean"
        lines = file.read_text(encoding="utf-8-sig").splitlines()
        require(len(lines) == 53 and lines[:4] == [
            "import CollatzLib.SixApplyCodec", f"namespace {ns}",
            "set_option maxRecDepth 20000", "set_option maxHeartbeats 6000000"
        ] and lines[-1] == f"end {ns}", f"unexpected format in {file.name}")
        for index in range(16):
            case = 16 * group + index
            bits = tuple(map(int, f"{case // 6:06b}"))
            tau = case % 6
            label = "[" + ",".join(map(str, bits)) + "]"
            name = f"{case:03}"
            prefix = f"def t{name}:Tree:="
            line = 4 + 3 * index
            decl, theorem, proof = lines[line:line + 3]
            try:
                require(decl.startswith(prefix), "unexpected tree declaration")
                require(theorem == f"theorem rc{name} (d:Data)(b:d.Core {label} {tau})"
                        f"(ns:d.NoSave {label}):False:=", "incorrect case statement")
                require(proof == f"  root_sound (s:={label}) (ta:={tau}) (tr:=t{name}) "
                        "(by decide) d b ns", "incorrect case proof reference")
                replay(decl[len(prefix):], make_rows(bits, tau), counts)
            except ValueError as e:
                raise ValueError(f"{file.name} lines {line+1}–{line+3}, case {name}, {e}") from e
    require(counts.trees == 384, "incomplete case coverage")
    require(counts.leaves == counts.trees + counts.direction + counts.length, "invalid tree counts")
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    default = Path(__file__).resolve().parent.parent / "lean"
    parser.add_argument("root", nargs="?", type=Path, default=default,
                        help="Lean project root containing app/CollatzLib")
    args = parser.parse_args()
    try:
        c = audit(args.root / "app" / "CollatzLib")
    except (OSError, ValueError) as e:
        print(f"FAIL  {e}", file=sys.stderr)
        return 1
    print(f"PASS  {c.trees} cases, {c.leaves} leaves, {c.entries} weighted entries")
    print(f"Checked all 33 coefficients of every leaf. Maximum mass {c.max_mass} < 2^96.")
    print(f"{c.direction} direction forks, {c.length} length forks, maximum depth {c.max_depth}")
    print(f"{c.joined_rows} guarded two-panel rows in {c.joined_leaves} leaves "
          f"across {c.joined_trees} cases")
    return 0


if __name__ == "__main__":
    sys.exit(main())
