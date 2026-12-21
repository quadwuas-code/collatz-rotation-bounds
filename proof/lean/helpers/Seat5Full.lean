import Theorems.Subspace
import Seat5Limited

/-! Full proof gate. Run only with the compiled upstream proof tree. -/
namespace Seat5

theorem checked_effective : Seat5EffectiveSpec.schmidt_subspace_effective :=
  @Theorems.schmidt_subspace_effective

#check @two_three_relation checked_effective
#print axioms Theorems.schmidt_subspace_effective
#print axioms Seat5.checked_effective

end Seat5
