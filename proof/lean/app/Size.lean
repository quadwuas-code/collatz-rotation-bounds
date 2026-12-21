import Split
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Magnitude estimates for a split into two disjoint supports.
All inequalities use natural numbers and hold for empty supports where applicable.
-/

namespace Seat5Subspace

open Finset

/-- Maximum magnitude on the support, with value zero on the empty support. -/
def mag {ι : Type} (s : Finset ι) (x : ι → ℤ) : ℕ :=
  s.sup fun i => (x i).natAbs

theorem CleanOn.ne_zero {ι : Type} {s : Finset ι} {x : ι → ℤ}
    (clean : CleanOn s x) {i : ι} (hi : i ∈ s) : x i ≠ 0 := by
  simpa only [sum_singleton] using
    clean {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)

theorem natAbs_le_mag {ι : Type} {s : Finset ι} {x : ι → ℤ}
    {i : ι} (hi : i ∈ s) : (x i).natAbs ≤ mag s x :=
  le_sup (f := fun j => (x j).natAbs) hi

theorem mag_pos {ι : Type} {s : Finset ι} {x : ι → ℤ}
    (clean : CleanOn s x) (hs : s.Nonempty) : 0 < mag s x := by
  obtain ⟨i, hi⟩ := hs
  exact (Int.natAbs_pos.mpr (clean.ne_zero hi)).trans_le (natAbs_le_mag hi)

theorem mag_subset {ι : Type} {s u : Finset ι} {x : ι → ℤ}
    (us : u ⊆ s) : mag u x ≤ mag s x :=
  sup_mono us

/-- Applying the coefficient differences grows the maximum by at most 2A. -/
theorem mag_transform {ι : Type} {s u : Finset ι} {x b : ι → ℤ} {c : ℤ} {A : ℕ}
    (ha : 1 ≤ A) (cb : c.natAbs ≤ A) (hb : ∀ i ∈ s, (b i).natAbs ≤ A)
    (us : u ⊆ s) : mag u (fun i => (c - b i) * x i) ≤ (2 * A) * mag s x := by
  -- Keep the caller's positive cap in the interface. This estimate even allows zero.
  have _ := ha
  apply Finset.sup_le
  intro i hi
  rw [Int.natAbs_mul, two_mul]
  exact Nat.mul_le_mul ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add cb (hb i (us hi))))
    (natAbs_le_mag (us hi))

/-- Triangle inequality with a common bound and an ambient count. -/
private theorem sum_bound {ι : Type} {s t : Finset ι} {x : ι → ℤ} {D : ℕ}
    (ts : t ⊆ s) (bd : ∀ i ∈ t, (x i).natAbs ≤ D) :
    (∑ i ∈ t, x i).natAbs ≤ s.card * D := by
  calc
    _ ≤ ∑ i ∈ t, (x i).natAbs := Int.natAbs_sum_le t x
    _ ≤ ∑ _i ∈ t, D := sum_le_sum bd
    _ = t.card * D := sum_const_nat fun _ _ => rfl
    _ ≤ s.card * D := Nat.mul_le_mul_right D (card_le_card ts)

/-- If a maximum occurs on u, estimate the complementary sum directly.
Otherwise use the balance identity to estimate the scaled complementary sum. -/
theorem size_split {ι : Type} [DecidableEq ι] {s u : Finset ι} {x b : ι → ℤ}
    {c : ℤ} {A : ℕ} (ha : 1 ≤ A) (cb : c.natAbs ≤ A)
    (hb : ∀ i ∈ s, (b i).natAbs ≤ A) (us : u ⊆ s)
    (cy : CleanOn u (fun i => (c - b i) * x i))
    (cz : c * (∑ j ∈ s \ u, x j) = -(∑ i ∈ u, b i * x i)) :
    mag s x * c.natAbs * (∑ j ∈ s \ u, x j).natAbs ≤
      s.card * A * mag u (fun i => (c - b i) * x i) * mag (s \ u) x := by
  -- Keep the caller's positive cap in the interface. This estimate even allows zero.
  have _ := ha
  let y (i : ι) := (c - b i) * x i
  have xu (i : ι) (hi : i ∈ u) : (x i).natAbs ≤ mag u y := by
    have dpos : 0 < (c - b i).natAbs :=
      Int.natAbs_pos.mpr (left_ne_zero_of_mul (cy.ne_zero hi))
    calc
      _ ≤ (c - b i).natAbs * (x i).natAbs := Nat.le_mul_of_pos_left _ dpos
      _ = (y i).natAbs := (Int.natAbs_mul _ _).symm
      _ ≤ mag u y := natAbs_le_mag hi
  by_cases hs : s = ∅
  · simp [hs, mag]
  obtain ⟨i, hi, hmax⟩ :=
    exists_mem_eq_sup s (nonempty_of_ne_empty hs) (fun j => (x j).natAbs)
  have eq : mag s x = (x i).natAbs := hmax
  by_cases hu : i ∈ u
  · have sw : (∑ j ∈ s \ u, x j).natAbs ≤ s.card * mag (s \ u) x :=
      sum_bound sdiff_subset fun _ hj => natAbs_le_mag hj
    calc
      _ ≤ mag u y * A * (s.card * mag (s \ u) x) :=
        Nat.mul_le_mul (Nat.mul_le_mul (eq.trans_le (xu i hu)) cb) sw
      _ = s.card * A * mag u y * mag (s \ u) x := by ac_rfl
  · have mw : mag s x ≤ mag (s \ u) x :=
      eq.trans_le (natAbs_le_mag (mem_sdiff.mpr ⟨hi, hu⟩))
    have scaled : c.natAbs * (∑ j ∈ s \ u, x j).natAbs ≤ s.card * (A * mag u y) := by
      rw [← Int.natAbs_mul, cz, Int.natAbs_neg]
      apply sum_bound us
      intro j hj
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hb j (us hj)) (xu j hj)
    rw [Nat.mul_assoc]
    calc
      _ ≤ mag (s \ u) x * (s.card * (A * mag u y)) := Nat.mul_le_mul mw scaled
      _ = s.card * A * mag u y * mag (s \ u) x := by ac_rfl

end Seat5Subspace
