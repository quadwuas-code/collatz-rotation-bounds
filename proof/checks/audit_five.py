"""Recheck the five-run linear contradictions using Python integers only.

Usage: python audit_five.py [path/to/lean]

This is a mathematical check of the generated cases. It reconstructs the
rows in FiveRunRows.lean independently and reads the branch supports from
FiveLayers00 through FiveLayers19. It neither invokes Lean nor certifies
the reduction from a real cycle to those inequalities.
"""

import argparse
import math
import re
from collections import Counter
from pathlib import Path


def require(condition, what):
    if not condition:
        raise ValueError(what)


def unit(i):
    return tuple(int(i == k) for k in range(28))


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def times(c, vector):
    return tuple(c * a for a in vector)


def sub(vector, *others):
    return add(vector, times(-1, add(*others)))


def row_table(bits, tau):
    """Return the lap, 55 core rows, 30 price rows and 5 pairs of choices."""
    L, E, R, J, G = [[unit(i+j) for j in range(5)] for i in (0, 5, 10, 15, 23)]
    initial = (unit(20), unit(21))
    gap = unit(22)
    lap = add(*L)
    fees = [add(l, e) for l, e in zip(L, E)]

    def pay(j, t):
        return J[j] if bits[j] == t else (0,) * 28

    phase = [[start] for start in initial]
    for t in (0, 1):
        for j in range(5):
            phase[t].append(sub(add(phase[t][-1], R[j]), fees[j], pay(j, t)))

    rows = [unit(i) for i in range(28)]
    rows.extend([sub(lap, times(1048576, gap)),
                 sub(add(E[0], gap), phase[0][0]),
                 sub(add(E[tau], gap), phase[1][tau])])
    for p in phase:
        rows.extend([sub(p[0], p[5]), sub(add(p[5], gap), p[0])])
    choices = {}
    for j in range(5):
        rows.extend([sub(times(12, R[j]), times(19, L[j])),
                     sub(times(27, L[j]), times(17, R[j])),
                     add(phase[0][j], gap), add(phase[1][j], gap)])
        choices[j] = tuple(sub(add(p[j], gap), G[j], fees[j]) for p in phase)
    for j in range(5):
        k = (j+1) % 5
        for t in (0, 1):
            u = phase[t][k]
            cost = add(G[j], G[k], times(2, add(u, gap)))
            for value in (add(R[j], G[j]), add(pay(j, 1-t), fees[k], G[k]), add(J[j], u)):
                rows.append(add(times(1000, sub(cost, value)), lap))
    require(len(rows) == 85, "row count")
    return lap, rows, choices


def exact_contradiction(forms, lap):
    """Find nonnegative integer weights summing the forms to -d*lap, d > 0.

    Eliminate using cross products and divide out common factors. Each
    supplied support has independent columns. Check the resulting integer
    identity directly, so the elimination itself need not be trusted.
    """
    n = len(forms)
    matrix = [list(row) for row in zip(*forms, times(-1, lap))]
    for j in range(n):
        pivot = next((i for i in range(j, 28) if matrix[i][j]), None)
        require(pivot is not None, f"dependent column {j}")
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        ref = matrix[j]
        for i, row in enumerate(matrix):
            if i == j or row[j] == 0:
                continue
            new = [ref[j]*a - row[j]*b for a, b in zip(row, ref)]
            content = math.gcd(*new) or 1
            matrix[i] = [x // content for x in new]

    d = math.lcm(*(matrix[i][i] for i in range(n)))
    weights = [matrix[i][-1] * (d // matrix[i][i]) for i in range(n)]
    require(d > 0 and min(weights) >= 0, "wrong coefficient sign")
    result = add(*(times(w, f) for w, f in zip(weights, forms)))
    require(result == times(-d, lap), "integer identity failed")


def read_vector(expr):
    expr = re.sub(r"\s+", "", expr)
    require(re.fullmatch(r"[+-]?\d+\*x\d+(?:[+-]\d+\*x\d+)*", expr), expr)
    row = [0] * 28
    for coeff, i in re.findall(r"([+-]?\d+)\*x(\d+)", expr):
        row[int(i)] += int(coeff)
    return tuple(row)


def check_case(index, source, depths):
    label = f"{index:03d}"
    statement, rest = source.split(":False:=by")
    tree, bridge = rest.split("def case")
    pattern = re.match(r"(\d+):Pattern:=⟨\[([01](?:,[01]){4})\],([0-4])⟩", bridge)
    require(pattern is not None and pattern[1] == label, "pattern number")
    bits = tuple(map(int, pattern[2].split(",")))
    tau = int(pattern[3])
    require(int(pattern[2].replace(",", ""), 2)*5 + tau == index, "pattern coverage")
    require(f"theorem bridge{label} " in bridge and f"apply linear{label} x" in bridge,
            "bridge number")
    lap, rows, choices = row_table(bits, tau)

    # Match each printed linear hypothesis to its independently computed row.
    head = f"{label} (x:Point)(period:0<"
    lines = statement.strip().splitlines()
    require(lines[0].startswith(head) and lines[0].endswith(")"), "period")
    require(read_vector(lines[0][len(head):-1]) == lap, "lap vector")
    fixed, alternatives = {}, {}
    for line in lines[1:]:
        match = re.fullmatch(r"\s*\((h|or)(\d+):0≤(.*)\)", line)
        require(match is not None, line)
        j = int(match[2])
        if match[1] == "h":
            require(read_vector(match[3]) == rows[j], f"row {j}")
            fixed[f"h{j}"] = rows[j]
        else:
            pair = tuple(map(read_vector, match[3].split(" ∨ 0≤")))
            require(pair == choices[j], f"choice {j}")
            alternatives[j] = pair
    indices = re.findall(r"convert in_rowAt baseAll (\d+) ", bridge)
    require([f"h{x}" for x in indices] == list(fixed), "bridge rows")
    picks = re.findall(r"rcases pick (\d+) ", bridge)
    require(list(map(int, picks)) == list(alternatives), "bridge choices")

    # Traverse both sides of each split. An unused choice is unrestricted.
    nodes = iter(line.strip() for line in tree.splitlines() if line.strip())

    def visit(selected):
        line = next(nodes).removeprefix("· ")
        branch = re.fullmatch(r"rcases or(\d+) with b\1\|b\1", line)
        if branch:
            j = int(branch[1])
            name = f"b{j}"
            require(name not in selected, "repeated branch")
            for option in alternatives[j]:
                visit({**selected, name: option})
            return
        leaf = re.fullmatch(r"linarith only \[period,([hb0-9,]+)\]", line)
        require(leaf is not None, line)
        available = {**fixed, **selected}
        exact_contradiction([available[key] for key in leaf[1].split(",")], lap)
        depths[len(selected)] += 1

    visit({})
    require(next(nodes, None) is None, "unvisited branch")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path, nargs="?", default=Path(__file__).resolve().parent.parent / "lean")
    folder = parser.parse_args().lean / "app" / "CollatzLib"
    dispatch = (folder / "AllFiveCases.lean").read_text(encoding="utf-8")
    indices = re.findall(r"exact bridge(\d+) period base pick", dispatch)
    require(indices == [f"{i:03d}" for i in range(160)], "dispatch coverage")
    depths = Counter()
    for batch in range(20):
        file = folder / f"FiveLayers{batch:02d}.lean"
        cases = file.read_text(encoding="utf-8").split("theorem linear")[1:]
        require(len(cases) == 8, file)
        for i, source in enumerate(cases, start=8*batch):
            try:
                check_case(i, source, depths)
            except Exception as error:
                raise ValueError(f"{file.name}, case {i:03d}: {error}") from error
    covered = sum(count * 2**(5-depth) for depth, count in depths.items())
    require(covered == 160*32, "assignment coverage")
    print(f"Verified 160 patterns and {sum(depths.values())} exact integer identities.")
    print(f"Leaves by split depth: {dict(sorted(depths.items()))}")
    print(f"Covered {covered} full sign, location and side assignments.")


if __name__ == "__main__":
    main()
