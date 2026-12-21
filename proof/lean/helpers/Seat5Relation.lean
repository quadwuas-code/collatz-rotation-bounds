import Seat5Product

open NumberField Height
namespace Seat5

variable {n : ℕ}

/-- The two natural functions here reduce to the frozen definitions without
importing the Collatz code into this experimental Mathlib-only module. -/
abbrev peakNat (a : Fin n → ℤ) := Finset.univ.sup fun i => (a i).natAbs

theorem gcd_cast_one (a : Fin n → ℤ)
    (h : (Finset.univ.gcd fun i => (a i).natAbs) = 1) :
    Finset.univ.gcd a = 1 := by
  rw [← Finset.normalize_gcd, normalize_eq_one, Int.isUnit_iff_natAbs_eq]
  apply Nat.eq_one_of_dvd_one
  rw [← h]
  exact Finset.dvd_gcd fun i hi => Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd hi)

theorem peak_int [Nonempty (Fin n)] (a : Fin n → ℤ) :
    (⨆ i, |a i|) = (peakNat a : ℤ) := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i => |a i|)
  have eq : peakNat a = (a j).natAbs := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.le_sup (f := fun i => (a i).natAbs)
      (Finset.mem_univ _))
    have h : |a i| ≤ |a j| := hj ▸ Finite.le_ciSup (fun k => |a k|) i
    exact_mod_cast (show ((a i).natAbs : ℤ) ≤ ((a j).natAbs : ℤ) by simpa using h)
  rw [← hj, eq, Int.natCast_natAbs]

theorem peak_inf [Nonempty (Fin n)] (a : Fin n → ℤ) :
    localMax Rat.infinitePlace ((↑) ∘ a : Fin n → ℚ) = (peakNat a : ℝ) := by
  rw [← Int.cast_natCast, ← peak_int]
  unfold localMax
  rw [Finite.map_iSup_of_monotone _ Int.cast_mono]
  simp [Int.norm_eq_abs]

theorem peak_mulHeight [Nonempty (Fin n)] (a : Fin n → ℤ)
    (h : (Finset.univ.gcd fun i => (a i).natAbs) = 1) :
    mulHeight ((↑) ∘ a : Fin n → ℚ) = (peakNat a : ℝ) := by
  rw [Rat.mulHeight_eq_max_abs_of_gcd_eq_one (gcd_cast_one a h), peak_int, Int.cast_natCast]

theorem pick_max [Nonempty (Fin n)] (x : Fin n → ℚ) (v : ℚ → ℝ) :
    ∃ k : Fin n, maximizes v x (some k) := by
  obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun i => v (x i))
  exact ⟨k, fun j h => by cases h; exact hk⟩

open Classical in
/-- An entirely algebraic simplification of the product after all three
maximizing rows have been replaced. In particular the total sum may have
either sign. -/
theorem product_rough (rough : ℤ → ℕ) (v₂ v₃ : FinitePlace ℚ) (ne : v₂ ≠ v₃)
    (value : ∀ z : ℤ, z ≠ 0 →
       Rat.infinitePlace (z : ℚ) * v₂ (z : ℚ) * v₃ (z : ℚ) = (rough z : ℝ))
    [Nonempty (Fin n)] (a : Fin n → ℤ)
    (hg : (Finset.univ.gcd fun i => (a i).natAbs) = 1)
    (ha : ∀ i, a i ≠ 0) (hs : (∑ i, a i) ≠ 0) (hH : 0 < peakNat a)
    (p : Fin n) (q : FinitePlace ℚ → Fin n)
    (hp : maximizes Rat.infinitePlace ((↑) ∘ a) (some p))
    (hq : ∀ v : FinitePlace ℚ, maximizes v ((↑) ∘ a) (some (q v))) :
    let x : Fin n → ℚ := (↑) ∘ a
    (∏ w : InfinitePlace ℚ, ∏ i, (w (frame (some p) i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      (∏ v ∈ ({v₂,v₃} : Finset (FinitePlace ℚ)), ∏ i,
        v (frame (some (q v)) i ⬝ᵥ x) / ⨆ j, v (x j)) =
      ((rough (∑ i, a i) * ∏ i, rough (a i) : ℕ) : ℝ) / (peakNat a : ℝ) ^ (n+1) := by
  let x : Fin n → ℚ := (↑) ∘ a
  let H : ℝ := (peakNat a : ℝ)
  have nz : H ≠ 0 := by unfold H; exact_mod_cast hH.ne'
  have hInf : localMax Rat.infinitePlace x = H := peak_inf a
  have hfin (v : FinitePlace ℚ) : localMax v x = 1 :=
    Rat.iSup_finitePlace_apply_eq_one_of_gcd_eq_one v (gcd_cast_one a hg)
  have hv (i : Fin n) :
      Rat.infinitePlace (x i) * v₂ (x i) * v₃ (x i) = (rough (a i) : ℝ) :=
    value (a i) (ha i)
  have hsum : (∑ i, x i) = ((∑ i, a i : ℤ) : ℚ) := by simp [x]
  have hfac : factor Rat.infinitePlace x (some p) * factor v₂ x (some (q v₂)) *
      factor v₃ x (some (q v₃)) = (rough (∑ i, a i) : ℝ) / H := by
    simp only [factor, Option.isSome_some, ↓reduceIte, hInf, hfin, div_one, hsum]
    rw [← value _ hs]
    ring
  have e := normalized_three_places v₂ v₃ ne x (some p) (fun v => some (q v)) hp
    (hq v₂) (hq v₃) (hInf ▸ nz) (by rw [hfin]; exact one_ne_zero)
    (by rw [hfin]; exact one_ne_zero)
  refine e.trans ?_
  rw [hfac, hInf, hfin, hfin, mul_one, mul_one]
  simp only [hv, Nat.cast_mul, Nat.cast_prod, pow_succ, H]
  ring

/-- Generic version of the finite-relation target. The arguments separate the
deep theorem, arithmetic of the three places and the numerical estimates. -/
theorem fin_relation (effective : Seat5EffectiveSpec.schmidt_subspace_effective)
    (rough : ℤ → ℕ) (K A : ℕ)
    (places : ∃ v₂ v₃ : FinitePlace ℚ, Ideal.absNorm v₂.maximalIdeal.asIdeal = 2 ∧
       Ideal.absNorm v₃.maximalIdeal.asIdeal = 3 ∧ ∀ z : ℤ, z ≠ 0 →
       Rat.infinitePlace (z : ℚ) * v₂ (z : ℚ) * v₃ (z : ℚ) = (rough z : ℝ))
    (small_real : ∀ n C H : ℕ, 0 < H → C^80000 * H < H^80000 →
       (C : ℝ) / (H : ℝ) ^ (n+1) ≤ (H : ℝ) ^ (-(n + 1 / ((↑(79999 : ℕ) : ℝ) + 1)) : ℝ))
    (large_real : ∀ n H : ℕ, 2 ≤ n → n ≤ 5 → K < H →
       threshold n 79999 * (1 + (Real.log 2 + Real.log 3)) ≤ Real.log (H : ℝ))
    (coefficient_real : ∀ n : ℕ, 2 ≤ n → n ≤ 5 →
       Real.exp (4 ^ n * (n + 1 : ℝ) ^ 2) ≤ (A : ℝ)) :
    ∀ (n : ℕ) (x : Fin n → ℤ), 2 ≤ n → n ≤ 5 →
      (Finset.univ.gcd fun i => (x i).natAbs) = 1 → (∀ i, x i ≠ 0) →
      (∑ i, x i) ≠ 0 → K < peakNat x →
      (rough (∑ i, x i) * ∏ i, rough (x i))^80000 * peakNat x < (peakNat x)^80000 →
      ∃ b : Fin n → ℤ, (∃ k, b k ≠ 0) ∧ (∀ i, (b i).natAbs ≤ A) ∧ (∑ i, b i * x i) = 0 := by
  intro n a hn hu hg ha hs hK hsmall
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v₂, v₃, h₂, h₃, value⟩ := places
  have ne : v₂ ≠ v₃ := fun h => by rw [h, h₃] at h₂; contradiction
  have ha0 : a ≠ 0 := fun h => hs (by simp [h])
  have hH : 0 < peakNat a := Nat.zero_le K |>.trans_lt hK
  let x : Fin n → ℚ := (↑) ∘ a
  obtain ⟨p, hp⟩ := pick_max x Rat.infinitePlace
  choose q hq using fun v : FinitePlace ℚ => pick_max x v
  have norm := product_rough rough v₂ v₃ ne value a hg ha hs hH p q hp hq
  obtain ⟨b, hb, _, eq, bounds⟩ := two_three_relation effective v₂ v₃ h₂ h₃
    (some p) (fun v => some (q v)) 79999 a ha0 (peakNat a : ℝ)
    (peak_mulHeight a hg).le (norm.trans_le (small_real n _ _ hH hsmall))
    (large_real n _ hn hu hK)
  refine ⟨b, Function.ne_iff.mp hb, fun i => ?_, eq⟩
  have lim := (bounds i).trans (coefficient_real n hn hu)
  exact_mod_cast (show ((b i).natAbs : ℝ) ≤ (A : ℝ) by simpa using lim)

end Seat5
#print axioms Seat5.peak_mulHeight
#print axioms Seat5.product_rough
#print axioms Seat5.fin_relation
