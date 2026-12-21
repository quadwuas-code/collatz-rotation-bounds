import Mathlib
import Rough

/-!
Identify the two finite places above 2 and 3 over the rationals.
Their normalizations are determined by the ideal norms in Mathlib.
-/
namespace Seat5

open NumberField
open CollatzLib.CycleShape.FiveRuns.Window

private theorem span_norm_nat (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

/-- For each rational prime, use its principal ideal in the ring of integers.
The multiplicity of this ideal in itself is one. On integers prime to it the
associated finite place has value one. -/
private theorem prime_place {p : ℕ} (hp : p.Prime) :
    ∃ v : FinitePlace ℚ, Ideal.absNorm v.maximalIdeal.asIdeal = p ∧
      v (p : ℚ) * (p : ℝ) = 1 ∧
      ∀ n : ℕ, ¬ p ∣ n → v (n : ℚ) = 1 := by
  let I := Ideal.span {(p : 𝓞 ℚ)}
  have hnorm : Ideal.absNorm I = p := span_norm_nat p
  have hirr : Irreducible (Ideal.absNorm I) := by
    rw [hnorm, Nat.irreducible_iff_prime]
    exact Nat.prime_iff.mp hp
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
    ⟨I, Ideal.isPrime_of_irreducible_absNorm hirr,
      fun h => hp.ne_zero (hnorm.symm.trans (Ideal.absNorm_eq_zero_iff.mpr h))⟩
  let v : FinitePlace ℚ := FinitePlace.mk P
  have hv : v.maximalIdeal.asIdeal = I := by
    rw [show v = FinitePlace.mk P from rfl, FinitePlace.maximalIdeal_mk]
  refine ⟨v, hv ▸ hnorm, ?_, ?_⟩
  · have hp' : (p : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h := v.apply_mul_absNorm_pow_eq_one hp'
    have hm : multiplicity I (Ideal.span {(p : 𝓞 ℚ)}) = 1 :=
      (Ideal.irreducible_of_irreducible_absNorm hirr).multiplicity_self
    rw [hv, hnorm, hm, pow_one, RingOfIntegers.coe_eq_algebraMap, map_natCast] at h
    exact h
  · intro n hn
    have notmem : (n : 𝓞 ℚ) ∉ v.maximalIdeal.asIdeal := by
      intro h
      have d := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr h)
      rw [hv, hnorm, span_norm_nat] at d
      exact hn d
    have h := (FinitePlace.norm_eq_one_iff_notMem ℚ v.maximalIdeal (n : 𝓞 ℚ)).mpr notmem
    rw [map_natCast, FinitePlace.norm_embedding_eq] at h
    exact h

private theorem rough_prime_dvd_six {p : ℕ} (hp : p.Prime) (hd : p ∣ 6) :
    rough (p : ℤ) = 1 := by
  have hpos : 0 < (p : ℤ).natAbs := by rw [Int.natAbs_natCast]; exact hp.pos
  obtain ⟨hc, hm⟩ := rough_spec hpos
  rw [Int.natAbs_natCast] at hm
  rcases hp.eq_one_or_self_of_dvd _ hm with h | h
  · exact h
  · rw [h] at hc
    exact (hp.coprime_iff_not_dvd.mp hc hd).elim

private theorem rough_nat_coprime {n : ℕ} (hp : 0 < n) (hn : n.Coprime 6) :
    rough (n : ℤ) = n := by
  have h : 0 < (n : ℤ).natAbs := by rw [Int.natAbs_natCast]; exact hp
  apply le_antisymm
  · simpa only [Int.natAbs_natCast] using Seat5Subspace.rough_le_abs (n : ℤ)
  · exact le_rough h hn (by rw [Int.natAbs_natCast])

private theorem eval_nat (v₂ v₃ : FinitePlace ℚ)
    (hp₂ : v₂ (2 : ℚ) * (2 : ℝ) = 1)
    (hp₃ : v₃ (3 : ℚ) * (3 : ℝ) = 1)
    (hu₂ : ∀ n : ℕ, ¬ 2 ∣ n → v₂ (n : ℚ) = 1)
    (hu₃ : ∀ n : ℕ, ¬ 3 ∣ n → v₃ (n : ℚ) = 1)
    (n : ℕ) :
    (n : ℝ) * v₂ (n : ℚ) * v₃ (n : ℚ) = (rough (n : ℤ) : ℝ) := by
  induction n using Nat.recOnMul with
  | zero => simp [Seat5Subspace.rough_zero]
  | one =>
    rw [rough_nat_coprime (by decide) (by decide)]
    simp
  | prime p hp =>
    by_cases h₂ : 2 ∣ p
    · obtain rfl := (hp.dvd_iff_eq (by decide : 2 ≠ 1)).mp h₂
      rw [rough_prime_dvd_six hp (by decide), hu₃ 2 (by decide)]
      simpa only [Nat.cast_ofNat, Nat.cast_one, mul_one, one_mul, mul_comm] using hp₂
    by_cases h₃ : 3 ∣ p
    · obtain rfl := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h₃
      rw [rough_prime_dvd_six hp (by decide), hu₂ 3 (by decide)]
      simpa only [Nat.cast_ofNat, Nat.cast_one, mul_one, one_mul, mul_comm] using hp₃
    have hc : p.Coprime 6 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h₂).symm.mul_right
        (Nat.prime_three.coprime_iff_not_dvd.mpr h₃).symm
    rw [hu₂ _ h₂, hu₃ _ h₃, mul_one, mul_one, rough_nat_coprime hp.pos hc]
  | mul a b ha hb =>
    rw [Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, Nat.cast_mul,
      Seat5Subspace.rough_mul, Nat.cast_mul, ← ha, ← hb]
    ac_rfl

/-- The exact three-place identity for the full divisor prime to six.
All multiplicities at primes outside 2 and 3 are retained. -/
theorem places : ∃ v₂ v₃ : NumberField.FinitePlace ℚ,
    Ideal.absNorm v₂.maximalIdeal.asIdeal = 2 ∧
    Ideal.absNorm v₃.maximalIdeal.asIdeal = 3 ∧
    ∀ z : ℤ, z ≠ 0 → Rat.infinitePlace (z : ℚ) * v₂ (z : ℚ) * v₃ (z : ℚ) =
      (rough z : ℝ) := by
  obtain ⟨v₂, hn₂, hp₂, hu₂⟩ := prime_place Nat.prime_two
  obtain ⟨v₃, hn₃, hp₃, hu₃⟩ := prime_place Nat.prime_three
  refine ⟨v₂, v₃, hn₂, hn₃, ?_⟩
  intro z hz
  have hn (n : ℕ) :
      Rat.infinitePlace ((n : ℤ) : ℚ) * v₂ ((n : ℤ) : ℚ) * v₃ ((n : ℤ) : ℚ) =
        (rough (n : ℤ) : ℝ) := by
    rw [Int.cast_natCast, Rat.infinitePlace_apply, abs_of_nonneg (Nat.cast_nonneg n),
      Rat.cast_natCast]
    exact eval_nat v₂ v₃ (by simpa using hp₂) (by simpa using hp₃) hu₂ hu₃ n
  have h := hn z.natAbs
  rw [Int.natCast_natAbs] at h
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · simpa only [abs_of_neg hneg, Int.cast_neg, map_neg_eq_map, rough_neg,
      Rat.infinitePlace_apply, abs_neg] using h
  · simpa only [abs_of_pos hpos] using h

#print axioms places

end Seat5

