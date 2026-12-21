import Rough

/-!
The common factors supported on 2 and 3 in a split cancellation estimate.
The proof first gives divisibility. The size inequality only needs additional
nonvanishing hypotheses to guarantee that its right side is positive.
-/
namespace Seat5Subspace

open CollatzLib.CycleShape.FiveRuns.Window

def smoothGcd {ι : Type} (s : Finset ι) (x : ι → ℤ) : ℕ :=
  smooth (s.gcd fun i => (x i).natAbs)

theorem smoothGcd_dvd {ι : Type} {s : Finset ι} {x : ι → ℤ} {i : ι}
    (hi : i ∈ s) : smoothGcd s x ∣ (x i).natAbs :=
  (smooth_dvd _).trans (Finset.gcd_dvd (f := fun j => (x j).natAbs) hi)

theorem smoothGcd_coprime {ι : Type} {s : Finset ι} {x : ι → ℤ} {r : ℕ}
    (hg : 0 < smoothGcd s x) (hr : r.Coprime 6) : (smoothGcd s x).Coprime r := by
  apply smooth_coprime _ hr
  apply Nat.pos_of_ne_zero
  intro hz
  simp [smoothGcd, smooth, hz] at hg

/-- Remove at most the product of the new coefficients from the smooth
common factor of the transformed list. The remainder divides each original
entry on the same support. -/
theorem smoothGcd_unscale {ι : Type} {u : Finset ι} {x d : ι → ℤ}
    (gy : 0 < smoothGcd u (fun i => d i * x i)) (i : ι) (hi : i ∈ u) :
    let G := smoothGcd u (fun j => d j * x j)
    G / G.gcd (∏ j ∈ u, (d j).natAbs) ∣ (x i).natAbs := by
  let G := smoothGcd u (fun j => d j * x j)
  let P := ∏ j ∈ u, (d j).natAbs
  apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left G P)
    (Nat.gcd_pos_of_pos_left P gy)).mpr
  apply Nat.dvd_gcd_mul_iff_dvd_mul.mpr
  have h : G ∣ (d i * x i).natAbs :=
    smoothGcd_dvd (x := fun j => d j * x j) hi
  rw [Int.natAbs_mul] at h
  exact h.trans (Nat.mul_dvd_mul_right (Finset.dvd_prod_of_mem (fun j => (d j).natAbs) hi) _)

/-- The common part of the residual divisors is paid by the original gcd.
Their lcm divides the scaled complementary sum and is coprime to its rough
part. No pairwise coprimality of the original coordinates is required. -/
theorem smooth_split_dvd {ι : Type} [DecidableEq ι] {s u : Finset ι}
    {x b : ι → ℤ} {c : ℤ} (us : u ⊆ s)
    (gy : 0 < smoothGcd u (fun i => (c - b i) * x i))
    (gz : 0 < smoothGcd (s \ u) x)
    (cz : c * (∑ j ∈ s \ u, x j) = -(∑ i ∈ u, b i * x i))
    (nz : (∑ j ∈ s \ u, x j) ≠ 0) :
    smoothGcd u (fun i => (c - b i) * x i) * smoothGcd (s \ u) x *
        rough (∑ j ∈ s \ u, x j) ∣
      (∏ i ∈ u, (c - b i).natAbs) * smoothGcd s x * c.natAbs *
        (∑ j ∈ s \ u, x j).natAbs := by
  let G := smoothGcd u (fun i => (c - b i) * x i)
  let Z := smoothGcd (s \ u) x
  let P := ∏ i ∈ u, (c - b i).natAbs
  let W := ∑ j ∈ s \ u, x j
  let D := G.gcd P
  let U := G / D
  have dG : D ∣ G := Nat.gcd_dvd_left G P
  have dP : D ∣ P := Nat.gcd_dvd_right G P
  have uG : U ∣ G := Nat.div_dvd_of_dvd dG
  have uX (i : ι) (hi : i ∈ u) : U ∣ (x i).natAbs :=
    smoothGcd_unscale (d := fun j => c - b j) (x := x) gy i hi
  have zX (j : ι) (hj : j ∈ s \ u) : Z ∣ (x j).natAbs := smoothGcd_dvd hj
  have common : U.gcd Z ∣ smoothGcd s x := by
    apply dvd_smooth
    · apply Finset.dvd_gcd
      intro i hi
      rw [← Finset.union_sdiff_of_subset us] at hi
      rcases Finset.mem_union.mp hi with h | h
      · exact (Nat.gcd_dvd_left U Z).trans (uX i h)
      · exact (Nat.gcd_dvd_right U Z).trans (zX i h)
    · intro r hr
      exact (smoothGcd_coprime gy hr).of_dvd_left ((Nat.gcd_dvd_left U Z).trans uG)
  have scaled : U.lcm Z ∣ c.natAbs * W.natAbs := by
    apply Nat.lcm_dvd
    · rw [← Int.natAbs_mul, Int.ofNat_dvd_left.symm, show c * W = _ from cz]
      apply dvd_neg.mpr
      exact Finset.dvd_sum fun i hi =>
        dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mpr (uX i hi)) _
    · have h : (Z : ℤ) ∣ W :=
        Finset.dvd_sum fun j hj => Int.ofNat_dvd_left.mpr (zX j hj)
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp h) _
  obtain ⟨hr, rd⟩ := rough_spec (Int.natAbs_pos.mpr nz)
  have cop : (U.lcm Z).Coprime (rough W) :=
    (((smoothGcd_coprime gy hr).of_dvd_left uG).mul_left
      (smoothGcd_coprime gz hr)).of_dvd_left (Nat.lcm_dvd_mul U Z)
  have both : U.lcm Z * rough W ∣ c.natAbs * W.natAbs :=
    cop.mul_dvd_of_dvd_of_dvd scaled (dvd_mul_of_dvd_right rd _)
  calc
    G * Z * rough W = D * (U.gcd Z * (U.lcm Z * rough W)) := by
      rw [← Nat.mul_assoc (U.gcd Z), Nat.gcd_mul_lcm, ← Nat.mul_assoc,
        ← Nat.mul_assoc, show D * U = G from Nat.mul_div_cancel' dG]
    _ ∣ P * (smoothGcd s x * (c.natAbs * W.natAbs)) :=
      Nat.mul_dvd_mul dP (Nat.mul_dvd_mul common both)
    _ = P * smoothGcd s x * c.natAbs * W.natAbs := by simp only [Nat.mul_assoc]

theorem smooth_split {ι : Type} [DecidableEq ι] {s u : Finset ι}
    {x b : ι → ℤ} {c : ℤ} (us : u ⊆ s)
    (gy : 0 < smoothGcd u (fun i => (c - b i) * x i))
    (gz : 0 < smoothGcd (s \ u) x)
    (cz : c * (∑ j ∈ s \ u, x j) = -(∑ i ∈ u, b i * x i))
    (hc : c ≠ 0) (hd : ∀ i ∈ u, c - b i ≠ 0)
    (nz : (∑ j ∈ s \ u, x j) ≠ 0) :
    smoothGcd u (fun i => (c - b i) * x i) * smoothGcd (s \ u) x *
        rough (∑ j ∈ s \ u, x j) ≤
      (∏ i ∈ u, (c - b i).natAbs) * smoothGcd s x * c.natAbs *
        (∑ j ∈ s \ u, x j).natAbs := by
  have p : 0 < ∏ i ∈ u, (c - b i).natAbs :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi =>
      Int.natAbs_ne_zero.mpr (hd i hi))
  have h : (smoothGcd s x : ℤ) ∣ ∑ j ∈ s \ u, x j :=
    Finset.dvd_sum fun j hj => Int.ofNat_dvd_left.mpr
      (smoothGcd_dvd (Finset.mem_sdiff.mp hj).1)
  have z := Int.natAbs_pos.mpr nz
  have g := Nat.pos_of_dvd_of_pos (Int.ofNat_dvd_left.mp h) z
  exact Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p g)
    (Int.natAbs_pos.mpr hc)) z) (smooth_split_dvd us gy gz cz nz)

#print axioms smoothGcd_dvd
#print axioms smoothGcd_coprime
#print axioms smoothGcd_unscale
#print axioms smooth_split_dvd
#print axioms smooth_split

end Seat5Subspace

