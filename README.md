# Effective bounds for Collatz cycles with five or six rotation mismatches

**Lean 4 proof supplement · v1.0**

[![DOI 10.5281/zenodo.25505449](https://zenodo.org/badge/DOI/10.5281/zenodo.25505449.svg)](https://doi.org/10.5281/zenodo.25505449)

[Sami Gashi](https://orcid.org/0009-0001-8811-0399) · Independent Researcher

[Paper I · Hexagon 2612.05621v1](https://hexagonmath.org/2612.05621v1) · [PDF](https://hexagonmath.org/pdf/2612.05621v1) · [Proof archive · Zenodo](https://doi.org/10.5281/zenodo.25505449)

[Read the theorem](proof/independent/RefereeClaim.lean) · [Check the proof](proof/README.md#rebuild-the-proof) · [Verification record](verification/recorded-checks.txt) · [Release files](https://github.com/quadwuas-code/collatz-rotation-bounds/releases/tag/v1.0)

## What the theorem says

Start at the smallest value in a positive Collatz cycle other than
`1 → 4 → 2 → 1`. Follow one lap, stopping at the first return. After each odd
input, write down the number of divisions by two needed to reach the next odd
number. Call the length of this circular list $a$.

If **some nonidentity rotation** changes exactly **five or six entries**, then

$$
a < 20{,}000{,}000\left(3+24\cdot 2^{192^{52}\cdot 80000^4\cdot 18^3}\right).
$$

Each changed position counts once, regardless of the size of the change.
The witnessing shift can have any order. The theorem bounds the number of odd
inputs. It leaves open the existence of shorter cycles, cycles without
such a rotation and nonrepeating orbits.
**The Collatz conjecture remains open.**

The [follow-up paper](https://hexagonmath.org/2612.06731v1) treats every fixed mismatch bound. The estimate here is smaller for exactly five or six mismatches. See the [separate Lean proof for Paper II](https://doi.org/10.5281/zenodo.25580691).

## Two ways to check the work

**Quick arithmetic checks.** In a clean checkout, use Python 3.10 or later.
The checks use the standard library and run offline.

```sh
python -I -B -X utf8 verify.py
```

This checks the file hashes, Lean import graph, numerical examples, grid
estimates and exact integer certificates. There are 1,324 five-mismatch
identities and 3,180 leaves in the six-mismatch case.

**Full proof replay.** Follow the [pinned build instructions](proof/README.md#rebuild-the-proof).
The 937 core Lean modules use Lean 4.36.0, Mathlib at `fc4f59e5` and eight
pinned dependencies. The main driver exports five declarations with their
dependencies for Nanoda. A separate command checks the two remaining Lean
files that express the result directly in terms of the ordinary Collatz rule.
Use an isolated environment and inspect the sources before compiling.

## Find the proof

| Mathematical question | Entry point |
| --- | --- |
| How are ordinary steps, odd inputs and shifts defined? | [Direct definitions](proof/independent/RefereeBridge.lean) |
| How does an ordinary cycle imply the bound? | [Referee.literal_claim](proof/independent/RefereeClaim.lean) and [Seat5.elementary_period](proof/lean/review/Elementary.lean) |
| Which certificate handles each mismatch count? | [Five](proof/lean/app/CollatzLib/FiveRunGenuine.lean) and [six](proof/lean/app/CollatzLib/SixActualGenuine.lean) |
| Which theorem supplies the height estimate? | [Effective subspace theorem](proof/lean/vendor/abc-lean/src/Theorems/Subspace.lean) and [its application](proof/lean/helpers/Seat5Full.lean) |
| Where is the proof assembled? | [Cancellation estimate](proof/lean/app/Seat5Application.lean) and [final period bound](proof/lean/app/Seat5Conclusion.lean) |

The file and namespace names retain `Seat5` from the original development.
The intermediate [bridge](proof/lean/app/Seat5Bridge.lean) explicitly assumes
a cancellation estimate. The final application supplies that estimate.
See [what the checkers verified](verification/README.md) for the exact scope.

## Match the manuscript

The exact file identified on page 18 is
[Collatz-Lean-v1.0.zip](https://github.com/quadwuas-code/collatz-rotation-bounds/releases/download/v1.0/Collatz-Lean-v1.0.zip).
Use that named asset when comparing its SHA-256 with the paper. GitHub's
automatically generated source downloads package the entire repository and
have different digests.

```text
8a2a2740e668abd386a5bef0cfc794640c262737d7b9eced02882805b1aeb060
```

The [proof/](proof/) directory is the complete extracted archive. To check
the ZIP against this checkout, put the asset beside `verify.py` and run

```sh
python -I -B -X utf8 verify.py --archive Collatz-Lean-v1.0.zip
```

## Credit and license

To cite this version of the proof, use the following reference or the
[machine-readable citation](CITATION.cff).

> Gashi, S. (2026). *Effective bounds for Collatz cycles with five or six rotation mismatches — Lean proof supplement* (Version 1.0) [Computer software]. Zenodo. [https://doi.org/10.5281/zenodo.25505449](https://doi.org/10.5281/zenodo.25505449)

The [credits](proof/README.md#credits-and-third-party-materials) describe
the author's direction of the research, AI assistance and the underlying
formal libraries.

The original proof code, scripts and documentation are available under
[Apache 2.0](LICENSE). See [NOTICE](NOTICE) and the
[upstream attribution](proof/lean/vendor/abc-lean/ATTRIBUTION.md) for
third-party material. The manuscript has separate terms.
