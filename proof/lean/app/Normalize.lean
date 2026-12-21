import Rough
import Size

/-! Primitive reduction on an arbitrary finite support. All coordinate
equalities used below are restricted to the support of the current list. -/

namespace Seat5Subspace

open CollatzLib.CycleShape.FiveRuns.Window

/-- Divide out the content of the coordinates on s. Both the maximum and
the signed sum scale by g. Relations on the primitive list lift to x, and
the product of the rough parts cannot increase on passing to that list. -/
theorem normalize_support {ι : Type} {s : Finset ι} {x : ι → ℤ}
    (hs : s.Nonempty) (hx : CleanOn s x) :
    ∃ (g : ℕ) (y : ι → ℤ),
      g = s.gcd (fun i => (x i).natAbs) ∧ 0 < g ∧
      (∀ i ∈ s, x i = (g : ℤ) * y i) ∧ CleanOn s y ∧
      s.gcd (fun i => (y i).natAbs) = 1 ∧
      mag s x = g * mag s y ∧
      (∑ i ∈ s, x i) = (g : ℤ) * ∑ i ∈ s, y i ∧
      (∏ i ∈ s, rough (y i)) ≤ (∏ i ∈ s, rough (x i)) ∧
      (∀ b : ι → ℤ, (∑ i ∈ s, b i * y i) = 0 → (∑ i ∈ s, b i * x i) = 0) := by
  let g := s.gcd (fun i => (x i).natAbs)
  let y (i : ι) := x i / (g : ℤ)
  have divides (i : ι) (hi : i ∈ s) : g ∣ (x i).natAbs :=
    Finset.gcd_dvd (f := fun i => (x i).natAbs) hi
  have gp : 0 < g := by
    obtain ⟨i, hi⟩ := hs
    exact Nat.pos_of_dvd_of_pos (divides i hi) (Int.natAbs_pos.mpr (hx.ne_zero hi))
  have scale (i : ι) (hi : i ∈ s) : x i = (g : ℤ) * y i :=
    (Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (divides i hi))).symm
  have abs_scale (i : ι) (hi : i ∈ s) : (x i).natAbs = g * (y i).natAbs := by
    rw [scale i hi, Int.natAbs_mul, Int.natAbs_natCast]
  have sum_scale (t : Finset ι) (ht : t ⊆ s) :
      (∑ i ∈ t, x i) = (g : ℤ) * ∑ i ∈ t, y i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i hi => scale i (ht hi))
  refine ⟨g, y, rfl, gp, scale, ?_, ?_, ?_, sum_scale s (Finset.Subset.refl _), ?_, ?_⟩
  · intro t ht nt z
    apply hx t ht nt
    rw [sum_scale t ht, z, mul_zero]
  · apply Nat.eq_of_mul_eq_mul_left gp
    calc
      g * s.gcd (fun i => (y i).natAbs) = s.gcd (fun i => g * (y i).natAbs) := by
        rw [Finset.gcd_mul_left]
        simp
      _ = s.gcd (fun i => (x i).natAbs) :=
        Finset.gcd_congr rfl (fun i hi => (abs_scale i hi).symm)
      _ = g * 1 := (Nat.mul_one g).symm
  · apply le_antisymm
    · apply Finset.sup_le
      intro i hi
      exact (abs_scale i hi).trans_le (Nat.mul_le_mul_left _ (natAbs_le_mag hi))
    · obtain ⟨i, hi, hm⟩ := Finset.exists_mem_eq_sup s hs (fun j => (y j).natAbs)
      rw [show mag s y = (y i).natAbs from hm, ← abs_scale i hi]
      exact natAbs_le_mag hi
  · apply Finset.prod_le_prod
    intro i hi
    rw [scale i hi, rough_mul]
    exact Nat.le_mul_of_pos_left _ (rough_pos (Int.ofNat_ne_zero.mpr gp.ne'))
  · intro b rel
    calc
      (∑ i ∈ s, b i * x i) = (g : ℤ) * ∑ i ∈ s, b i * y i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [scale i hi, mul_left_comm]
      _ = 0 := by rw [rel, mul_zero]

#print axioms normalize_support

end Seat5Subspace

