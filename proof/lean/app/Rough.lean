import Seat5Bridge

/-! Factorization away from 2 and 3 for the cancellation induction. -/

namespace Seat5Subspace

open CollatzLib.CycleShape.FiveRuns.Window

theorem rough_zero : rough 0 = 0 := by
  simp [rough]

theorem rough_pos {x : ℤ} (hx : x ≠ 0) : 0 < rough x :=
  le_rough (Int.natAbs_pos.mpr hx) (by decide : Nat.Coprime 1 6) (one_dvd _)

theorem rough_le_abs (x : ℤ) : rough x ≤ x.natAbs := by
  by_cases hx : x = 0
  · rw [hx, rough_zero]
    exact Nat.zero_le _
  · have hp := Int.natAbs_pos.mpr hx
    exact Nat.le_of_dvd hp (rough_spec hp).2

/-- A divisor of a product splits into one divisor from each factor.
Taking the largest divisors coprime to six thus preserves multiplication. -/
theorem rough_mul (a x : ℤ) : rough (a*x) = rough a * rough x := by
  by_cases ha : a = 0
  · simp only [ha, zero_mul, rough_zero]
  by_cases hx : x = 0
  · simp only [hx, mul_zero, rough_zero]
  have pa := Int.natAbs_pos.mpr ha
  have px := Int.natAbs_pos.mpr hx
  have pm := Int.natAbs_pos.mpr (mul_ne_zero ha hx)
  apply le_antisymm
  · obtain ⟨cp, hd⟩ := rough_spec pm
    rw [Int.natAbs_mul] at hd
    obtain ⟨u, v, du, dv, eq⟩ := Nat.dvd_mul.mp hd
    rw [← eq] at cp ⊢
    exact Nat.mul_le_mul (le_rough pa (cp.of_dvd_left (dvd_mul_right _ _)) du)
      (le_rough px (cp.of_dvd_left (dvd_mul_left _ _)) dv)
  · obtain ⟨ca, da⟩ := rough_spec pa
    obtain ⟨cx, dx⟩ := rough_spec px
    apply le_rough pm (ca.mul_left cx)
    rw [Int.natAbs_mul]
    exact Nat.mul_dvd_mul da dx

theorem rough_mul_le (a x : ℤ) : rough (a*x) ≤ a.natAbs * rough x := by
  rw [rough_mul]
  exact Nat.mul_le_mul_right _ (rough_le_abs a)

/-- Untransformed entries remain in the complementary product, including
entries whose transformed values vanished or were discarded. -/
theorem rough_product_split {ι : Type} [DecidableEq ι] {s u : Finset ι}
    (us : u ⊆ s) (d x : ι → ℤ) :
    (∏ i ∈ u, rough (d i*x i)) * (∏ j ∈ s \ u, rough (x j)) ≤
      (∏ i ∈ u, (d i).natAbs) * (∏ i ∈ s, rough (x i)) := by
  have bound : (∏ i ∈ u, rough (d i*x i)) ≤ ∏ i ∈ u, (d i).natAbs * rough (x i) :=
    Finset.prod_le_prod fun i _ => rough_mul_le _ _
  rw [Finset.prod_mul_distrib] at bound
  refine (Nat.mul_le_mul_right _ bound).trans_eq ?_
  rw [Nat.mul_assoc, Nat.mul_comm (∏ i ∈ u, rough (x i)), Finset.prod_sdiff us]

/-- The complementary divisor supported on 2 and 3. At zero we set it to 0. -/
def smooth (n : ℕ) : ℕ := n / rough (n : ℤ)

theorem smooth_mul_rough (x : ℤ) : smooth x.natAbs * rough x = x.natAbs := by
  have eq : rough (x.natAbs : ℤ) = rough x := by simp only [rough, Int.natAbs_natCast]
  rw [smooth, eq]
  apply Nat.div_mul_cancel
  by_cases hx : x = 0
  · rw [hx]
    exact dvd_zero _
  · exact (rough_spec (Int.natAbs_pos.mpr hx)).2

theorem smooth_mul_rough_nat (n : ℕ) : smooth n * rough (n : ℤ) = n := by
  simpa only [Int.natAbs_natCast] using smooth_mul_rough (n : ℤ)

theorem smooth_dvd (n : ℕ) : smooth n ∣ n :=
  ⟨rough (n : ℤ), (smooth_mul_rough_nat n).symm⟩

theorem smooth_one : smooth 1 = 1 :=
  Nat.eq_one_of_dvd_one (smooth_dvd 1)

theorem smooth_pos {n : ℕ} (hn : 0 < n) : 0 < smooth n :=
  Nat.pos_of_dvd_of_pos (smooth_dvd n) hn

/-- A common divisor with a number coprime to six could be moved to
the rough factor. Its maximality forces that divisor to be one. -/
theorem smooth_coprime {n r : ℕ} (hn : 0 < n) (hr : r.Coprime 6) :
    (smooth n).Coprime r := by
  have hp : 0 < (n : ℤ).natAbs := by rw [Int.natAbs_natCast]; exact hn
  have hp' := rough_pos (Int.natAbs_pos.mp hp)
  apply Nat.gcd_eq_one_iff.mpr
  intro c hs hc
  have cp := (hr.of_dvd_left hc).mul_left (rough_spec hp).1
  have hd : c * rough (n : ℤ) ∣ (n : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact (Nat.mul_dvd_mul_right hs _).trans (dvd_of_eq (smooth_mul_rough_nat n))
  have le : c * rough (n : ℤ) ≤ 1 * rough (n : ℤ) := by
    rw [one_mul]
    exact le_rough hp cp hd
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right le hp')
    (Nat.pos_of_dvd_of_pos hs (smooth_pos hn))

theorem dvd_smooth {d n : ℕ} (hd : d ∣ n) (hs : ∀ r : ℕ, r.Coprime 6 → d.Coprime r) :
    d ∣ smooth n := by
  by_cases hn : n = 0
  · simp [hn, smooth]
  have hp : 0 < (n : ℤ).natAbs := by rw [Int.natAbs_natCast]; exact Nat.pos_of_ne_zero hn
  apply (hs _ (rough_spec hp).1).dvd_of_dvd_mul_right
  rw [smooth_mul_rough_nat]
  exact hd

#print axioms rough_pos
#print axioms rough_mul
#print axioms rough_product_split
#print axioms smooth_mul_rough
#print axioms smooth_coprime
#print axioms dvd_smooth

end Seat5Subspace

