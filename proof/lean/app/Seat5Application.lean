import Descent
import PeriodCore
import Seat5Relation
import Seat5Places
import Seat5Constants

/-!
Together these maps use only the stated effective subspace theorem.
The dependency-free claim about that theorem is isolated in Seat5Full.
-/
set_option exponentiation.threshold 80000
namespace Seat5
open CollatzLib.CycleShape.FiveRuns CollatzLib.CycleShape.FiveRuns.Window Seat5Subspace

private theorem dyadic_eq (e : ℕ) : dyadic e = (2:ℕ)^e := rfl
theorem K_eq : K = 2 ^ (6 * B) := dyadic_eq (6 * B)
theorem B_eq : B = 2 ^ exponent := dyadic_eq exponent
private theorem scaleFacts (b k : ℕ) (hb : 200000 ≤ b) (eq : k = 2^(6*b)) :
    0 < k ∧ costFactor A * (2*A) ≤ k := by
  rw [eq]
  exact ⟨Nat.two_pow_pos _, price_limit (A := A) (a := 73728) (B := b) (Nat.le_refl _)
    (Nat.le_trans (by decide : 14 + 13*73728 ≤ 6*200000) (Nat.mul_le_mul_left 6 hb))⟩

theorem positive_K : 0 < K := (scaleFacts B K B_large K_eq).1
theorem positive_A : 0 < A := Nat.two_pow_pos 73728
theorem budget_ok : costFactor A * (2*A) ≤ K := (scaleFacts B K B_large K_eq).2

theorem relations (effective : Seat5EffectiveSpec.schmidt_subspace_effective) :
    FinRelation K A :=
  fin_relation effective rough K A places small_real large_real coefficient_real

theorem effective_cancel (effective : Seat5EffectiveSpec.schmidt_subspace_effective) :
    Cancellation K :=
  (relations effective).cancellation positive_K positive_A budget_ok

theorem both_bounds (effective : Seat5EffectiveSpec.schmidt_subspace_effective) :
    FewTermBound ∧ FourTermBound :=
  (relations effective).both positive_K positive_A budget_ok

private theorem heightAt {k b : ℕ} (eq : k = 2^(6*b)) (p : 0 < k)
    (h : Cancellation k) {n : ℕ} (z : PrimitiveTuple n) :
    peak z.v ≤ 2^(20000*(3+24*b)) :=
  tuple_dyadic_cap (K := k) (B := b) (h.tuple_lt p z).le eq.le

private theorem lengthAt {k b : ℕ} (eq : k = 2^(6*b)) (p : 0 < k)
    (h : Cancellation k) {n a : ℕ} (z : PrimitiveTuple n) (growth : 2^a < (peak z.v)^1000) :
    a < 20000000*(3+24*b) :=
  period_of_tuple_cap (K := k) (B := b) growth (h.tuple_lt p z).le eq.le

/-- Height for every arity from 3 through 6. -/
theorem tuple_height (effective : Seat5EffectiveSpec.schmidt_subspace_effective)
    {n : ℕ} (z : PrimitiveTuple n) :
    peak z.v ≤ 2^(20000*(3+24*B)) :=
  @heightAt K B K_eq positive_K (effective_cancel effective) n z

theorem tuple_period (effective : Seat5EffectiveSpec.schmidt_subspace_effective)
    {n a : ℕ} (z : PrimitiveTuple n) (growth : 2^a < (peak z.v)^1000) :
    a < 20000000*(3+24*B) :=
  @lengthAt K B K_eq positive_K (effective_cancel effective) n a z growth

end Seat5
#print axioms Seat5.relations
#print axioms Seat5.budget_ok
#print axioms Seat5.effective_cancel
#print axioms Seat5.both_bounds
#print axioms Seat5.tuple_height
#print axioms Seat5.tuple_period
