import Size
import Rough

/-! Passing from a relation on a standard finite type to a relation on a support. -/

namespace Seat5Subspace

open CollatzLib.CycleShape.FiveRuns.Window

/-- The primitive finite-coordinate relation needed for the induction. -/
def FinRelation (K A : ℕ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℤ), 2 ≤ n → n ≤ 5 → whole x = 1 →
    (∀ i, x i ≠ 0) → (∑ i, x i) ≠ 0 → K < peak x →
    (rough (∑ i, x i) * ∏ i, rough (x i)) ^ 80000 * peak x < (peak x) ^ 80000 →
    ∃ b : Fin n → ℤ, (∃ k, b k ≠ 0) ∧ (∀ i, (b i).natAbs ≤ A) ∧
      (∑ i, b i * x i) = 0

/-- Transfer the relation to an arbitrary finite support, putting zero outside it. -/
theorem FinRelation.on_support {K A : ℕ} (rel : FinRelation K A)
    {ι : Type} [DecidableEq ι] (s : Finset ι) (x : ι → ℤ)
    (lo : 2 ≤ s.card) (hi : s.card ≤ 5) (prim : s.gcd (fun i => (x i).natAbs) = 1)
    (clean : CleanOn s x) (large : K < mag s x)
    (gap : (rough (∑ i ∈ s, x i) * ∏ i ∈ s, rough (x i)) ^ 80000 * mag s x <
      (mag s x) ^ 80000) :
    ∃ b : ι → ℤ, (∃ k ∈ s, b k ≠ 0) ∧ (∀ i ∈ s, (b i).natAbs ≤ A) ∧
      (∑ i ∈ s, b i * x i) = 0 := by
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let y (j : Fin s.card) := x (e j)
  have back (i : ↥s) : y (e.symm i) = x i := by
    simp only [y, Equiv.apply_symm_apply]
  have re_sum (f : ι → ℤ) : (∑ j, f (e j)) = ∑ i ∈ s, f i :=
    (e.sum_comp (fun i : ↥s => f i)).trans (s.sum_coe_sort f)
  have sy : (∑ j, y j) = ∑ i ∈ s, x i := re_sum x
  have py : (∏ j, rough (y j)) = ∏ i ∈ s, rough (x i) :=
    (e.prod_comp (fun i : ↥s => rough (x i))).trans (s.prod_coe_sort (fun i => rough (x i)))
  have gy : whole y = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← prim]
    apply Finset.dvd_gcd
    intro i hi'
    have h : whole y ∣ (y (e.symm ⟨i, hi'⟩)).natAbs :=
      Finset.gcd_dvd (f := fun j => (y j).natAbs) (Finset.mem_univ _)
    rw [back] at h
    exact h
  have my : peak y = mag s x := by
    apply le_antisymm
    · exact Finset.sup_le fun j _ => natAbs_le_mag (x := x) (e j).property
    · apply Finset.sup_le
      intro i hi'
      have h : (y (e.symm ⟨i, hi'⟩)).natAbs ≤ peak y :=
        Finset.le_sup (f := fun j => (y j).natAbs) (Finset.mem_univ _)
      rw [back] at h
      exact h
  have ny (j) : y j ≠ 0 := clean.ne_zero (e j).property
  have ty : (∑ j, y j) ≠ 0 := by
    rw [sy]
    exact clean s (Finset.Subset.refl _) (Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) lo))
  obtain ⟨d, ⟨k, dk⟩, bd, eq⟩ := rel s.card y lo hi gy ny ty
    (by rw [my]; exact large) (by rw [sy, py, my]; exact gap)
  let b (i : ι) : ℤ := if h : i ∈ s then d (e.symm ⟨i, h⟩) else 0
  have be (j : Fin s.card) : b (e j) = d j := by
    simp only [b, dite_eq_left (e j).property, Subtype.coe_eta, Equiv.symm_apply_apply]
  refine ⟨b, ⟨e k, (e k).property, ?_⟩, ?_, ?_⟩
  · rw [be]
    exact dk
  · intro i hi'
    simp only [b, dite_eq_left hi']
    exact bd _
  · rw [← re_sum (fun i => b i * x i)]
    simp only [be]
    exact eq

end Seat5Subspace
