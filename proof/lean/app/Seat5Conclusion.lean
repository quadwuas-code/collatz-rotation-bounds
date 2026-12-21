import Seat5Full
import Seat5Period

/-!
The actual public proof and both real Seat 5 extraction chains.
No abbreviated declarations or extra assumptions.
-/
namespace Seat5
open CollatzLib.CycleShape.FiveRuns

theorem checked_bounds : Window.FewTermBound ∧ FourTermBound :=
  both_bounds checked_effective

theorem checked_period : FiveOrSixBound B :=
  five_or_six_from_effective checked_effective

#print axioms Seat5.checked_effective
#print axioms Seat5.checked_bounds
#print axioms Seat5.checked_period
end Seat5
