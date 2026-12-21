# Effective bounds for Collatz cycles with five or six rotation mismatches

**Formal proof supplement · Version 1.0 · December 2026**

[Sami Gashi](https://orcid.org/0009-0001-8811-0399) · Independent Researcher

## The statement

Read a single least period of a positive Collatz cycle with minimum greater than 1.
Let `a` count the odd inputs in that period. After each odd input, record the
number of halvings before the next odd input. If some nonidentity cyclic shift
of this list changes exactly five or exactly six entries, then

```text
a < 20,000,000 × (3 + 24 × 2^(192^52 × 80,000^4 × 18^3)).
```

The theorem allows every proper shift and any sizes of the differences.
It leaves open the existence of shorter cycles in these families, cycles with
other patterns, and trajectories that never repeat.

The main statement is [Seat5.elementary_period](lean/review/Elementary.lean).
For a formulation based on an explicit iteration of the ordinary rule, read
[Referee.literal_claim](independent/RefereeClaim.lean) and its
[definitions](independent/RefereeBridge.lean). That check uses a single period
for the minimum and an existential quantifier for the shift. Its proof converts
these hypotheses into the ones used by `Seat5.elementary_period`.

## Quick checks

Extract into a new, empty directory. Run these commands from the directory
containing this README using Python 3.10 or later. All use the standard library.
Review any code before running it.

```text
python -I -B -X utf8 checks/check_files.py
python -I -B -X utf8 lean/rebuild.py
python -I -B -X utf8 checks/examples.py
python -I -B -X utf8 checks/audit_grid.py lean
python -I -B -X utf8 checks/audit_five.py lean
python -I -B -X utf8 checks/audit_six.py lean
```

The first command checks every other file against [SHA256SUMS.txt](SHA256SUMS.txt).
The second checks the original [source hashes](lean/sources.json), module counts
and import graph. These tests check internal consistency. They cannot establish
authenticity or mathematical correctness.

The four arithmetic checks cover the worked examples, the harmonic sum
certificate, 160 five-mismatch patterns with 1,324 identities, and 384
six-mismatch trees with 3,180 leaves. They use exact integer and rational
arithmetic. Lean supplies the proofs connecting these calculations to cycles.

## Rebuild the proof

Use a trusted, isolated environment. Lean may execute code during compilation.
The driver itself supplies no sandbox and does not download packages.
Prepare the following directories under a common parent, called `BASE` in the
commands below.

```text
BASE/
  lean-4.36.0/bin/      lean, leanexport, nanoda_bin
  mathlib4/             Git checkout with compiled Mathlib
    .lake/packages/     Eight pinned Git checkouts with compiled libraries
```

Use the platform's ordinary executable suffix. The compiler must report
Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
Check out [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use the exact repository URLs,
package names and revisions in the [Lake manifest](lean/vendor/abc-lean/lake-manifest.json).
Build Mathlib and its dependencies separately with this compiler, preserving
the manifest pins. Each package should have compiled objects in
`.lake/build/lib/lean/`. Git must be on the command path.

Use short paths, especially on Windows. Replace `BASE` and `STAGE` with absolute
directory paths. Start with a new, empty `STAGE` outside both `BASE` and the
extracted package. Allow several hours for a serial build and ample free space
for compiled objects, logs and an export of roughly 1.5 GB.

```text
python -I -B -X utf8 lean/rebuild.py --base BASE
python -I -B -X utf8 lean/rebuild.py --base BASE --stage STAGE --nanoda
python -I -B -X utf8 independent/check_literal.py --base BASE --stage STAGE
```

1. The environment check inspects compiler and Git revisions, tracked changes
   and the Mathlib aggregate object. It trusts the installed binaries and
   existing library builds and ignores untracked files.
2. The main driver compiles 937 modules, audits the axiom reports, then
   exports the five claims below and invokes Nanoda. The historical replay
   used lean4export format 3.1.0 and Nanoda 0.4.17. Omitting `--nanoda`
   runs only the Lean build and axiom audit, which need neither
   `leanexport` nor `nanoda_bin`.
3. The final, optional command uses the same completed stage. It checks
   two additional Lean modules and the axiom report for `Referee.literal_claim`.
   It uses a fresh temporary directory alongside the stage. It trusts the
   compiled objects in that stage, so run it directly after a successful build.

Each step should exit with code zero. For the full replay, check the final
Nanoda success line printed by the driver and inspect the logs in the stage.
To repeat the main build, use a different empty stage.

## Proof map and scope of the recorded checks

The original inventory has 326 application modules, five helpers, 604
modules from the public theorem library and two modules defining the final
export statements. The separate `independent/` directory contributes two more
Lean files, outside that original inventory.

| Question | Where to look |
| --- | --- |
| What is an ordinary step and how are mismatches counted? | [Statement](lean/app/Collatz/Statement.lean), [odd steps](lean/app/CollatzLib/OddCompression.lean), [mismatches](lean/app/CollatzLib/OddMismatchMass.lean) |
| What does each cycle yield? | [Five mismatches](lean/app/CollatzLib/FiveRunGenuine.lean) and [six mismatches](lean/app/CollatzLib/SixActualGenuine.lean) |
| Where does the effective subspace theorem enter? | [Theorem proof](lean/vendor/abc-lean/src/Theorems/Subspace.lean), [application to the required specification](lean/helpers/Seat5Full.lean) and [small relations](lean/helpers/Seat5Relation.lean) |
| How does the argument reach a period bound? | [Cancellation](lean/app/Seat5Application.lean), [period](lean/app/Seat5Period.lean) and [conclusion](lean/app/Seat5Conclusion.lean) |

The earlier verification run on Windows rebuilt all 937 modules. Nanoda
accepted the proof export for the following five claims and their dependencies.
The corresponding Lean axiom reports were as follows.

| Exported declaration | Reported axioms |
| --- | --- |
| `Seat5Export.tuple_claims` | `propext`, `Classical.choice`, `Quot.sound` |
| `Seat5Export.period_claim` | `propext`, `Classical.choice`, `Quot.sound` |
| `Seat5Export.scale` | `propext` |
| `Seat5Export.exponent` | `propext` |
| `Seat5.elementary_period` | `propext`, `Classical.choice`, `Quot.sound` |

The first four appear in [VerifyConclusion.lean](lean/review/VerifyConclusion.lean).
Lean separately accepted `Referee.literal_claim` with the same three permitted
axioms. That statement was outside the Nanoda export. The recorded results
concern these declarations and their dependencies. The checkers do not
evaluate the exposition, novelty or authorship of the paper.

Version 1.0 preserves the bytes of all 937 sources, the two separate Lean
files, the original build driver, the pin files, the third-party notices
and the core source inventory. Packaging checks compared those bytes with
the earlier materials and reran the arithmetic and inventory checks. The
historical Lean and Nanoda results are reported here separately from those
packaging checks. The independent statement runner and package integrity
checker are new utilities.

## Credits and third-party materials

Sami Gashi directed the research. Astra 6.2 assisted with the original
mathematical research, formal proof code and manuscript draft. OpenAI
Codex assisted with version 1.0 preparation. The additional statement files
and arithmetic audits come from an AI-assisted technical review. The names
`RefereeBridge` and `RefereeClaim` refer to the role of these checks and
do not indicate journal peer review.

The supplement includes a subset of [lsernau/abc-lean](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16)
at revision `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, a Lean development
based on the work of Alpöge and collaborators. The helper
[Seat5EffectiveSpec.lean](lean/helpers/Seat5EffectiveSpec.lean) adapts the
statement of the effective theorem from that project's `Statements.lean`.
The accompanying proof is obtained through `Seat5Full.lean`.

See the upstream [attribution](lean/vendor/abc-lean/ATTRIBUTION.md),
[notice](lean/vendor/abc-lean/NOTICE), [Apache 2.0 license](lean/vendor/abc-lean/LICENSE)
and [Mathlib license](lean/vendor/abc-lean/third_party/mathlib/LICENSE).
The upstream notices apply to their respective materials.
