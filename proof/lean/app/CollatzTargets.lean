import Collatz.Statement

/-!
# The two half-targets

Both are definitions of propositions. Neither is asserted here.
Together they are equivalent to `Collatz.Conjecture`; that equivalence is
proved in `CollatzGlue.lean`.

These statements are frozen. An attempt proves one of them as written.
-/

namespace Collatz

/--
The cycle half. A positive number that returns to itself after at least one
step is 1, 2 or 4. Defined here, not asserted.
-/
def NoOtherCycle : Prop :=
  ∀ n k : Nat, 0 < n → 0 < k → iterate k n = n → n = 1 ∨ n = 2 ∨ n = 4

/--
The boundedness half. Every positive start has a bounded orbit: no sequence
grows forever. Defined here, not asserted.
-/
def AllBounded : Prop :=
  ∀ n : Nat, 0 < n → ∃ B : Nat, ∀ k : Nat, iterate k n ≤ B

end Collatz
