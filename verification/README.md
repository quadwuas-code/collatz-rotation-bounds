# What the checkers verified

## Theorem and inputs

The [ordinary-cycle statement](../proof/lean/review/Elementary.lean) uses the
first return to the odd minimum of a nontrivial positive cycle and requires
a particular shift with five or six disagreements. The shift disappears
from the bound, so existence of one such shift suffices. The
[second formulation](../proof/independent/RefereeClaim.lean) explicitly
quantifies over that shift and computes its distance with modular indexing.

The [ordinary map](../proof/lean/app/Collatz/Statement.lean) and the
[background targets](../proof/lean/app/CollatzTargets.lean) also define
broader propositions. Their definitions do not prove them. Only the
restricted period bound is claimed here.

## Recorded verification on 21 December 2026

The [selected output](recorded-checks.txt) records the original verification.
The Windows run compiled the 937 core modules against installed, pinned
Lean and Mathlib inputs. The five exported declarations and all their
dependencies passed an independent replay with Nanoda 0.4.17. The
[axiom table](../proof/README.md#proof-map-and-scope-of-the-recorded-checks)
gives the results individually. Only `propext`, `Classical.choice` and
`Quot.sound` appear in the export.

Lean separately checked `Referee.literal_claim` using two additional files.
This declaration was outside the five-root Nanoda export. Its role is to
compare the formal definitions with the explicit description of an
ordinary Collatz cycle.

The recorded export digest describes that run. Different serialization
orders or tool builds can change a generated export. The release provides
source code and commands to reproduce the check. The installed toolchain,
compiled dependencies and the 1.47 GB intermediate export are external to
the repository. The earlier run used prebuilt Mathlib objects and trusted
the installed executables. No human peer review or claim of priority is
implied.

## Release checks

Run the commands below from the repository root. Keep the extracted
`proof/` directory unchanged. Its inventory rejects modified, additional
or missing files, including files produced by an editor.

| Goal | Command |
| --- | --- |
| Check the tree and run the arithmetic audits | `python -I -B -X utf8 verify.py` |
| Compare the original ZIP with the manuscript digest and the tree | `python -I -B -X utf8 verify.py --archive Collatz-Lean-v1.0.zip` |
| Also test an installed toolchain | `python -I -B -X utf8 verify.py --base BASE` |

For the last command, replace `BASE` with the absolute path in the
[environment layout](../proof/README.md#rebuild-the-proof). It compiles
`Collatz.Statement`, `CollatzTargets`, `CollatzLib.CycleShape` and
`Seat5EffectiveSpec` in temporary storage to test the compiler, Mathlib
and module search path. Use a temporary directory outside the repository
and toolchain. This four-module test and the arithmetic audits are smaller
checks. Follow the full replay procedure to verify the theorem independently.

The versioned archive has its own [file inventory](../proof/SHA256SUMS.txt).
All 955 files can also be browsed directly under [proof/](../proof/).
Their original line endings are significant for byte comparison.
