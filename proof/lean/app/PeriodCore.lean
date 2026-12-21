import Init

/-!
Integer arithmetic for the Seat 5 cycle-period experiment.
Every bound involving a height estimate takes the estimate as a hypothesis.
No analytic claim is contained in this module.
-/
set_option exponentiation.threshold 20000
namespace Seat5Subspace

/-- A ceiling expressed in bits converts directly into a period ceiling. -/
theorem period_of_dyadic_cap {a H b : Nat} (growth : 2^a < H^1000)
    (cap : H ≤ 2^b) : a < 1000*b := by
  have h := Nat.lt_of_lt_of_le growth (Nat.pow_le_pow_left cap 1000)
  rw [← Nat.pow_mul, Nat.mul_comm b 1000] at h
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h

/-- This improves the old C^1000 ceiling using only the same input. -/
theorem period_of_height_cap {a H C : Nat} (growth : 2^a < H^1000)
    (cap : H ≤ C) : a < 1000*(C.log2+1) := by
  exact period_of_dyadic_cap growth (Nat.le_trans cap (Nat.le_of_lt Nat.lt_log2_self))

/-- The power of two from the conditional cancellation argument is symbolic.
There is no need to evaluate it. -/
theorem tuple_dyadic_cap {H K B : Nat}
    (small : H ≤ (5*K^4)^20000) (rate : K ≤ 2^(6*B)) :
    H ≤ 2^(20000*(3+24*B)) := by
  have four : K^4 ≤ 2^(24*B) := by
    have h := Nat.pow_le_pow_left rate 4
    rw [← Nat.pow_mul, Nat.mul_comm (6*B) 4, ← Nat.mul_assoc] at h
    exact h
  have base : 5*K^4 ≤ 2^(3+24*B) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (by decide : 5 ≤ 2^3) four
  rw [Nat.mul_comm 20000 _, Nat.pow_mul]
  exact Nat.le_trans small (Nat.pow_le_pow_left base 20000)

/-- No rounding of real logarithms, and no enumeration of possible heights. -/
theorem period_of_tuple_cap {a H K B : Nat} (growth : 2^a < H^1000)
    (small : H ≤ (5*K^4)^20000) (rate : K ≤ 2^(6*B)) :
    a < 20000000*(3+24*B) := by
  have h := period_of_dyadic_cap growth (tuple_dyadic_cap small rate)
  rw [← Nat.mul_assoc] at h
  exact h

/-- Both actual Seat 5 extraction theorems use the same threshold. -/
theorem period_with_short_case {a K B : Nat} (hB : 4096 ≤ B) (rate : K ≤ 2^(6*B))
    (extract : 2^40 ≤ a → ∃ H : Nat, 2^a < H^1000 ∧ H ≤ (5*K^4)^20000) :
    a < 20000000*(3+24*B) := by
  by_cases large : 2^40 ≤ a
  · obtain ⟨H, growth, small⟩ := extract large
    exact period_of_tuple_cap growth small rate
  · have ceiling : 2^40 ≤ 20000000*(3+24*4096) := by decide
    exact Nat.lt_of_lt_of_le (Nat.lt_of_not_le large)
      (Nat.le_trans ceiling
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hB) _)))

end Seat5Subspace

#print axioms Seat5Subspace.period_of_dyadic_cap
#print axioms Seat5Subspace.period_of_height_cap
#print axioms Seat5Subspace.tuple_dyadic_cap
#print axioms Seat5Subspace.period_of_tuple_cap
#print axioms Seat5Subspace.period_with_short_case
