import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-!
The support step in the cancellation estimate.  Indexing by positions keeps
distinct occurrences of the same integer separate.
-/

namespace Seat5Subspace

open Finset

/-- Every nonempty subsum on these positions is nonzero. -/
def CleanOn {ι : Type} (s : Finset ι) (x : ι → ℤ) : Prop :=
  ∀ t : Finset ι, t ⊆ s → t.Nonempty → ∑ i ∈ t, x i ≠ 0

/-- Choose a smallest support representing the scaled total after eliminating
the index k. Its complement keeps the original entries, and its sum satisfies
the second identity even if zero subsums were deleted. -/
theorem split_clean {ι : Type} [DecidableEq ι] {s : Finset ι} {x b : ι → ℤ}
    (clean : CleanOn s x) (rel : ∑ i ∈ s, b i * x i = 0) {k : ι}
    (hk : k ∈ s) (nz : b k ≠ 0) :
    ∃ u : Finset ι, u ⊆ s ∧ u.Nonempty ∧ k ∉ u ∧
      CleanOn u (fun i => (b k - b i) * x i) ∧ CleanOn (s \ u) x ∧
      (∑ i ∈ u, (b k - b i) * x i) = b k * ∑ i ∈ s, x i ∧
      b k * (∑ j ∈ s \ u, x j) = -(∑ i ∈ u, b i * x i) := by
  let y (i : ι) := (b k - b i) * x i
  let target := b k * ∑ i ∈ s, x i
  have target_ne : target ≠ 0 :=
    mul_ne_zero nz (clean s (Subset.refl _) ⟨k, hk⟩)
  have full : ∑ i ∈ s.erase k, y i = target := by
    rw [sum_erase s (show y k = 0 by simp [y])]
    simp only [y, sub_mul, sum_sub_distrib, ← Finset.mul_sum, rel, sub_zero, target]
  let candidates := (s.erase k).powerset.filter (fun t => ∑ i ∈ t, y i = target)
  have exists_support : candidates.Nonempty :=
    ⟨s.erase k, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), full⟩⟩
  obtain ⟨u, hu, least⟩ := exists_min_image candidates Finset.card exists_support
  obtain ⟨hsub, repr⟩ := mem_filter.mp hu
  have ue := mem_powerset.mp hsub
  have us : u ⊆ s := ue.trans (erase_subset k s)
  have un : u.Nonempty := by
    apply nonempty_of_ne_empty
    intro h
    apply target_ne
    simpa only [h, sum_empty] using repr.symm
  have ku : k ∉ u := fun h => notMem_erase k s (ue h)
  have cu : CleanOn u y := by
    intro t tu nt zero
    have smaller : u \ t ∈ candidates := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans ue), ?_⟩
      rw [sum_sdiff_eq_sub tu, repr, zero, sub_zero]
    exact (not_lt_of_ge (least _ smaller)) (card_lt_card (sdiff_ssubset tu nt))
  have cw : CleanOn (s \ u) x :=
    fun t ht => clean t (ht.trans sdiff_subset)
  refine ⟨u, us, un, ku, cu, cw, repr, ?_⟩
  rw [sum_sdiff_eq_sub us, mul_sub]
  change target - _ = _
  rw [← repr]
  simp only [y, sub_mul, sum_sub_distrib, ← Finset.mul_sum]
  rw [sub_right_comm, sub_self, zero_sub]

/-- The two supports strictly decrease in size and use each position once. -/
theorem split_sizes {ι : Type} [DecidableEq ι] {s u : Finset ι} {k : ι}
    (hk : k ∈ s) (us : u ⊆ s) (un : u.Nonempty) (ku : k ∉ u) :
    u.card < s.card ∧ (s \ u).card < s.card ∧ u.card + (s \ u).card = s.card := by
  refine ⟨card_lt_card ((ssubset_iff_of_subset us).mpr ⟨k, hk, ku⟩),
    card_lt_card (sdiff_ssubset us un), ?_⟩
  exact (Nat.add_comm _ _).trans (card_sdiff_add_card_eq_card us)

end Seat5Subspace
