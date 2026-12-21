import Seat5Conclusion

/-!
A second statement of the final result for independent export.
No helper states a result for cycles with arbitrary rotations.
-/
namespace Seat5Export
open Collatz CollatzLib.CycleShape CollatzLib.CycleShape.FiveRuns
open CollatzLib.CycleShape.ValuationDistance

theorem tuple_claims : Window.FewTermBound ∧ FourTermBound := Seat5.checked_bounds

theorem period_claim :
    ∀ {d : ℕ} (cycle : RowReturn d), cycle.n % 2 = 1 →
    (∀ i, cycle.n ≤ iterate i cycle.n) →
    ∀ j, 0 < j → j < d * cycle.g →
      (oddHamming (d * cycle.g) cycle.n (hopIter j cycle.n) = 5 ∨
       oddHamming (d * cycle.g) cycle.n (hopIter j cycle.n) = 6) →
      d * cycle.g < 20000000 * (3 + 24*Seat5.B) := Seat5.checked_period

theorem scale : Seat5.B = 2^Seat5.exponent := Seat5.B_eq
theorem exponent : Seat5.exponent = 192^52 * 80000^4 * 18^3 := rfl

#print axioms tuple_claims
#print axioms period_claim
#print axioms scale
#print axioms exponent
end Seat5Export
