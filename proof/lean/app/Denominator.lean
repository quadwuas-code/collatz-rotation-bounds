import Cost
import SmoothSplit
import Normalize

/-!
For a list of integers, the denominator includes the part of its common
divisor supported on 2 and 3. This allows the induction to use overlapping
prime support without counting any original index twice.
-/
namespace Seat5Subspace
open CollatzLib.CycleShape.FiveRuns.Window

variable {ι : Type} {s u : Finset ι} {x b : ι → ℤ}

def cost (s : Finset ι) (x : ι → ℤ) : ℕ :=
  smoothGcd s x * rough (∑ i ∈ s, x i) * ∏ i ∈ s, rough (x i)

theorem sg_pos (clean : CleanOn s x) (ne : s.Nonempty) : 0 < smoothGcd s x := by
  obtain ⟨i, hi⟩ := ne
  exact Nat.pos_of_dvd_of_pos (smoothGcd_dvd hi) (Int.natAbs_pos.mpr (clean.ne_zero hi))

theorem cost_pos (clean : CleanOn s x) (ne : s.Nonempty) : 0 < cost s x := by
  apply Nat.mul_pos (Nat.mul_pos (sg_pos clean ne) (rough_pos (clean s (fun _ h => h) ne)))
  exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi =>
    (rough_pos (clean.ne_zero hi)).ne')

theorem one_entry (clean : CleanOn s x) (one : s.card = 1) :
    mag s x ≤ cost s x := by
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp one
  have h := rough_pos (clean.ne_zero (Finset.mem_singleton_self i))
  simp only [mag, Finset.sup_singleton, cost, smoothGcd, Finset.gcd_singleton,
    Finset.prod_singleton, Finset.sum_singleton, normalize_eq, smooth_mul_rough]
  exact Nat.le_mul_of_pos_right _ h

theorem normalized_cost {g : ℕ} {y : ι → ℤ}
    (eg : g = s.gcd (fun i => (x i).natAbs))
    (es : (∑ i ∈ s, x i) = (g : ℤ) * ∑ i ∈ s, y i)
    (ep : (∏ i ∈ s, rough (y i)) ≤ ∏ i ∈ s, rough (x i)) :
    g * (rough (∑ i ∈ s, y i) * ∏ i ∈ s, rough (y i)) ≤ cost s x := by
  unfold cost smoothGcd
  rw [es, rough_mul, ← eg, ← Nat.mul_assoc, ← Nat.mul_assoc, smooth_mul_rough_nat]
  exact Nat.mul_le_mul_left _ ep

theorem cost_split [DecidableEq ι] {c : ℤ} {A : ℕ}
    (ha : 1 ≤ A) (cb : c.natAbs ≤ A) (hb : ∀ i ∈ s, (b i).natAbs ≤ A)
    (us : u ⊆ s) (arity : s.card ≤ 5) (un : u.Nonempty) (vn : (s \ u).Nonempty)
    (cy : CleanOn u (fun i => (c-b i)*x i)) (cv : CleanOn (s \ u) x)
    (cs : (∑ i ∈ u, (c-b i)*x i) = c * ∑ i ∈ s, x i)
    (cz : c * (∑ j ∈ s \ u, x j) = -(∑ i ∈ u, b i * x i)) (hc : c ≠ 0) :
    mag s x * cost u (fun i => (c-b i)*x i) * cost (s \ u) x ≤
       costFactor A * cost s x * mag u (fun i => (c-b i)*x i) * mag (s \ u) x := by
  have hd : ∀ i ∈ u, c-b i ≠ 0 := fun i hi => left_ne_zero_of_mul (cy.ne_zero hi)
  have sm := smooth_split us (sg_pos cy un) (sg_pos cv vn) cz hc hd
    (cv _ (fun _ h => h) vn)
  have small : (∏ i ∈ u, (c-b i).natAbs) ≤ (2*A)^5 := by
    calc
      _ ≤ ∏ _i ∈ u, 2*A := Finset.prod_le_prod fun i hi =>
        (Int.natAbs_sub_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add cb (hb i (us hi)))
      _ = (2*A)^u.card := Finset.prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) ((Finset.card_le_card us).trans arity)
  apply cost_step (size_split ha cb hb us cy cz) sm _
    (rough_product_split us (fun i => c-b i) x) arity small
  rw [cs]
  exact (rough_mul_le _ _).trans (Nat.mul_le_mul_right _ cb)

end Seat5Subspace
#print axioms Seat5Subspace.cost_split
#print axioms Seat5Subspace.normalized_cost
#print axioms Seat5Subspace.one_entry
