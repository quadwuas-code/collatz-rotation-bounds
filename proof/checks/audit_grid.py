"""Independent integer checks for the one-slope harmonic certificate.

Run with Python 3.9+ and an optional Lean project directory. No Lean executable,
imports from the project, or network access are used. This checks arithmetic
and the generated rows' dependencies. The underlying counting lemmas and
their application to a first-return orbit require a mathematical argument.
"""

import argparse
from fractions import Fraction
from functools import lru_cache
from math import comb
from pathlib import Path
import re


BASE = 2**17
P = 10**7
R = 34
GATES = (8 * R - 17) * 8


def check(condition, what):
    if not condition:
        raise ValueError(what)


def raw_base():
    """Recompute distances to 1 in the raw map by strong induction."""
    distance = [0] * BASE
    for n in range(2, BASE):
        x, steps = n, 0
        while x >= n:
            x = 3 * x + 1 if x % 2 else x // 2
            steps += 1
            check(steps <= 10000, f"no verified descent for {n}")
        check(0 < x < n, f"invalid descent for {n}")
        distance[n] = steps + distance[x]
    print(f"Raw base: 1 through {BASE - 1} reach 1. Maximum {max(distance)} steps"
          f" (first at {distance.index(max(distance))}).")


def short_step(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def octet(x):
    factor = 1
    for _ in range(8):
        if x % 2:
            factor *= 3
        x = short_step(x)
    return x, factor


def children(f, r, m, y, p):
    return tuple((f - 1, r + i * m, 2 * m, short_step(y + i * p),
                  p * (3 if (y + i * p) % 2 else 1)) for i in (0, 1))


def basin(f, r, m, y, p):
    """Numerical octetBasin with X = BASE and F = 100, using direct steps."""
    if f == 0:
        return False
    if r >= BASE or (m >= BASE and r < 2):
        return True
    if y < r and (p <= m or r + m >= BASE):
        return True
    if r < 2 and y + p < r + m and p <= m:
        return True
    if r + m >= BASE:
        if r < 2:
            return True
        for _ in range(100):
            if y < r:
                return True
            y = octet(y)[0]
        return y < r
    return all(basin(*child) for child in children(f, r, m, y, p))


def audit_basis(lib):
    data = (lib / "OctetBasin.lean").read_text(encoding="utf-8")
    match = re.search(r"^def octetData : ℕ:=(\d+)$", data, re.M)
    check(match, "missing octet table")
    table = int(match[1])
    for r in range(256):
        code = table >> (26 * r)
        check((code % 8192, (code // 8192) % 8192) == octet(r), f"octet {r}")

    lines = (lib / "BasisFast17.lean").read_text(encoding="utf-8").splitlines()
    i = next(i for i, line in enumerate(lines) if line.startswith("private theorem"))
    nodes, used = {}, set()
    joins = singles = steps = 0
    while lines[i].startswith("private theorem"):
        row = re.fullmatch(r"private theorem basis_17_(\d+) : octetBasin 131072 100 "
                           r"(\d+) (\d+) (\d+) (\d+) (\d+)=true := (.+)", lines[i])
        check(row, f"unexpected basis line {i+1}")
        i += 1
        idx, f, r, m, y, p = map(int, row.groups()[:6])
        args = (f, r, m, y, p)
        proof = row[7]
        label = f"basis_17_{idx}"
        check(idx not in nodes and f > 0, label)
        if proof == "by decide":
            check(basin(*args), label + " numerical leaf")
        elif proof == "by":
            singles += 1
            check(r + m >= BASE and lines[i] == "  apply octet_single (by decide)", label)
            i += 1
            current, fuel = y, 100
            while lines[i].startswith("  apply octet_step"):
                step = re.fullmatch(r"  apply octet_step \(z:=(\d+)\) \(by decide\)", lines[i])
                current = octet(current)[0]
                check(step and int(step[1]) == current and fuel > 0, label + " jump")
                i += 1
                steps += 1
                fuel -= 1
            check(current < r and lines[i] == "  exact octet_done (by decide)", label)
            i += 1
        else:
            join = re.fullmatch(r"octet_join \(by decide\) basis_17_(\d+) basis_17_(\d+)", proof)
            check(join and r + m < BASE, label + " join")
            ids = tuple(map(int, join.groups()))
            check(tuple(nodes.get(j) for j in ids) == children(*args), label + " children")
            used.update(ids)
            joins += 1
        nodes[idx] = args
    check(nodes.get(1) == (19, 0, 1, 0, 1) and set(nodes) - used == {1}, "basis root")
    check(set(nodes) == set(range(1, 2344)), "basis coverage")
    check(lines[i:] == [
        "theorem basin131072 {n : ℕ} (p:0<n) (lo:n<131072) : ∃j,Collatz.iterate j n=1"
        " := octetBasin_basin basis_17_1 n p lo", "end CollatzLib.CycleShape"], "basis export")
    print(f"Octets: 256 entries, {len(nodes)} rows, {joins} joins, {singles} explicit"
          f" singletons, {steps} explicit jumps, {len(nodes)-joins-singles} numerical leaves.")


@lru_cache(None)
def word_counts(m, d, z):
    """Cross-check the five-term plus geometric bound against the full tail."""
    direct = sum(comb(m, j) for j in range(d, m + 1))
    c, bound, j = comb(m, d), 0, d
    for _ in range(z):
        if j > m:
            break
        bound += c
        c, remainder = divmod(c * (m - j), j + 1)
        check(remainder == 0, f"binomial division at {(m, j)}")
        j += 1
    if j <= m:
        if m - j < j + 1:
            bound += (j + 1) * c // (j + 1 - (m - j))
        else:
            bound += 2**m
    check(direct <= bound, f"underpriced tail at {(m, d, z)}")
    return direct, bound


def bundle(i, X, Y, m, d, J, z):
    """Disjoint windows at a common d, so the good images are counted once."""
    direct = price = 0
    for k in range(J + 1):
        upper = X >> k
        lower = upper // 2 if k < J else 0
        t = max(0, m - k)
        M = 2 ** (t + 1)
        Q = (upper - lower + M - 1) // M
        check(lower + (Q - 1) * M < upper <= lower + Q * M, f"cover {i}/{k}")
        check(2**d * 3**d * upper + 3**d * M <= 2**d * M * Y, f"height {i}/{k}")
        words, estimate = word_counts(t, d, z)
        direct += (Q - Q // 3) * words
        price += (Q - Q // 3) * estimate
    return direct, price


def audit_grid(lib):
    lines = (lib / "OneSlopeBundle.lean").read_text(encoding="utf-8").splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("private theorem"))
    tag = "s3_b17_l8_k272_"
    check(lines[start:start+3] == [
        f"private theorem {tag}0 : OddCensus {BASE} 0 ∧ GridScore {P} {BASE} 0 := by",
        "  have z : OddCensus 131072 0:=OddCensus.base (fun n hp h=>basin131072 hp h)",
        "  exact ⟨z,GridScore.base (by decide) z⟩"], "grid root")
    name = re.compile(rf"private theorem {tag}(\d+) : OddCensus (\d+) (\d+) ∧ "
                      r"GridScore (\d+) (\d+) (\d+) :=")
    proof = re.compile(r"  checked_bundle \(m:=(\d+)\) \(d:=(\d+)\) \(J:=(\d+)\) \(z:=(\d+)\) "
                       rf"{tag}(\d+)\.1 {tag}(\d+)\.2 \(by decide\)")
    rows = [(BASE, 0, 0)]
    direct_caps = [0]
    direct_score = Fraction(0)
    cursor = start + 3
    windows = exact_caps = rounded_scores = 0
    for i in range(1, GATES + 1):
        header, gate = name.fullmatch(lines[cursor]), proof.fullmatch(lines[cursor + 1])
        check(header and gate, f"unexpected grid format in row {i}")
        cursor += 2
        index, X, cap, scale, threshold, score = map(int, header.groups())
        m, d, J, z, census_id, score_id = map(int, gate.groups())
        check(index == i and scale == P > 0 and (J, z) == (3, 5), f"parameters {i}")
        check(X == threshold == (8 + i % 8) * 2 ** (14 + i // 8), f"knot {i}")
        check(census_id < i and score_id == i - 1, f"references {i}")
        Y, old_cap, _ = rows[census_id]
        U, _, old_score = rows[score_id]
        check(0 < U <= X and old_score <= score, f"order {i}")
        direct, price = bundle(i, X, Y, m, d, J, z)
        windows += J + 1
        check(old_cap + price <= cap, f"cap {i}")
        debit = scale * cap * (X - U)
        delta = score - old_score
        check(debit <= delta * U * X, f"score {i}")
        exact_caps += old_cap + price == cap
        rounded_scores += (delta - 1) * U * X < debit
        rows.append((X, cap, score))
        # Independently propagate exact binomial tails and unrounded increments.
        direct_caps.append(direct_caps[census_id] + direct)
        direct_score += Fraction(direct_caps[i] * (X - U), U * X)
        check(direct_caps[i] <= cap and direct_score <= Fraction(score, P), f"direct {i}")
    X, cap, score = rows[-1]
    check(lines[cursor:] == [
        f"theorem verified_grid_{tag} : OddCensus {X} {cap} ∧ GridScore {P} {X} {score}"
        f" := {tag}{GATES}", "end CollatzLib.CycleShape"], "grid export")
    print(f"Grid: {GATES} gates, {windows} windows, {word_counts.cache_info().currsize}"
          f" distinct tail triples. {exact_caps} tight caps, {rounded_scores} minimal score increments.")
    print(f"Endpoint: X=2^{8*R}, cap={cap}, score={score}/{P}.")
    return X, cap, score, direct_score + Fraction(direct_caps[-1], X)


def decimal_floor(value, digits=18):
    whole, frac = divmod(value.numerator, value.denominator)
    return f"{whole}.{frac * 10**digits // value.denominator:0{digits}d}"


def finish(X, cap, score, direct_low):
    # For r >= 27, 4*243^r <= 256^r by induction. With U=256^r <= Y
    # and W=2^(5r), V=243^r, we have W*V*(2Y)+V*U <= 3*W*V*Y <= W*U*Y.
    check(X == 2 ** (8 * R) and R >= 27, "tail cutoff")
    check(4 * 243**27 <= 256**27 and 243 <= 256, "shell height")
    # Weight sum (3+5)^(8r-1). Each bad word has weight >= 84375^r/3.
    # Dividing the count bound by the dyadic lower endpoint leaves 2*rho^r.
    rho = Fraction(65536, 84375)
    check(3**3 * 5**5 == 84375 and 3 + 5 == 8, "tilt")
    check(rho == Fraction(8**8, 84375 * 2**8) and 0 < rho < 1, "rate")
    check(8 * 2 <= 72 * (1 - rho), "geometric series")
    tail = 72 * rho**R
    low = Fraction(score, P) + Fraction(cap, X)
    target = Fraction(207, 100)
    check(direct_low <= low and low + tail < target, "harmonic budget")
    # log(513/512) >= 1 - 512/513, and 355*log(513/512) < log 2.
    check(513**355 < 2 * 512**355 and target < Fraction(3 * 355, 513), "log 2")
    print("Exact total:", low + tail)
    print("Decimal displays truncated at 18 places:")
    for name, value in (("cap/X", Fraction(cap, X)), ("tail", tail),
                        ("total", low + tail), ("slack below 2.07", target - low - tail),
                        ("full binomial tails, no rounding, same high tail", direct_low + tail)):
        print(f"  {name}: {decimal_floor(value)}")
    print("PASS: total < 207/100 < 3*355/513 < 3 log 2.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, nargs="?", default=Path(__file__).resolve().parent.parent / "lean")
    lib = parser.parse_args().root / "app" / "CollatzLib"
    raw_base()
    audit_basis(lib)
    finish(*audit_grid(lib))


if __name__ == "__main__":
    main()
