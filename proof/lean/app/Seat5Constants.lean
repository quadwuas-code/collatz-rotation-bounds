import Seat5Limited

/-!
Arithmetic for the effective rational theorem with at most five retained
terms. The threshold is compared symbolically before any small numerical
calculation so that no large height is evaluated.
-/
namespace Seat5

def dyadic (e : ℕ) : ℕ := 2 ^ e
def exponent : ℕ := 192 ^ 52 * 80000 ^ 4 * 18 ^ 3
def B : ℕ := dyadic exponent
def K : ℕ := dyadic (6 * B)
def A : ℕ := 2 ^ 73728

private theorem power_lower (e : ℕ) (he : 18 ≤ e) : 200000 ≤ dyadic e :=
  (show 200000 ≤ (2 : ℕ) ^ 18 by decide).trans (Nat.pow_le_pow_right (by decide) he)

private theorem exponent_lower : 18 ≤ exponent := by
  exact (show 18 ≤ 192 by decide).trans <|
    (Nat.le_self_pow (by decide : (52 : ℕ) ≠ 0) 192).trans <|
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 80000) (n := 4))).trans <|
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 18) (n := 3))

theorem B_large : 200000 ≤ B := power_lower exponent exponent_lower

private theorem root_product {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    {m : ℕ} (hm : m ≠ 0) (s : x ^ m * y ≤ y ^ m) (n : ℕ) :
    x / y ^ (n+1) ≤ y ^ (-(n + 1 / (m : ℝ)) : ℝ) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have root : (y ^ (1 / (m : ℝ))) ^ m = y := by
    rw [← Real.rpow_mul_natCast hy.le, div_mul_cancel₀ _ hm', Real.rpow_one]
  have prod : x * y ^ (1 / (m : ℝ)) ≤ y := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg hx (Real.rpow_nonneg hy.le _)) hy.le hm).mp
    rw [mul_pow, root]
    exact s
  rw [Real.rpow_neg hy.le, Real.rpow_add hy, Real.rpow_natCast, ← one_div,
    div_le_div_iff₀ (pow_pos hy _) (mul_pos (pow_pos hy _) (Real.rpow_pos_of_pos hy _)),
    one_mul, pow_succ, mul_left_comm]
  exact mul_le_mul_of_nonneg_left prod (pow_pos hy _).le

theorem small_real (n C H : ℕ) (h : 0 < H) (s : C^80000 * H < H^80000) :
    (C : ℝ) / (H : ℝ) ^ (n+1) ≤
      (H : ℝ) ^ (-(n + 1 / ((↑(79999 : ℕ) : ℝ) + 1)) : ℝ) := by
  have hp : 0 < (H : ℝ) := by exact_mod_cast h
  rw [← Nat.cast_add_one]
  apply root_product (Nat.cast_nonneg C) hp (by decide)
  have gap := Nat.cast_le (α := ℝ) |>.mpr s.le
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at gap
  exact gap

private theorem power_cast_bound (z e : ℕ) (hz : z ≤ e) :
    (2 : ℝ) ^ z ≤ (dyadic e : ℝ) := by
  unfold dyadic
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) hz

private theorem threshold_bound (n : ℕ) (hn : n ≤ 5) :
    threshold n 79999 ≤ (B : ℝ) := by
  have hc : (rows n).card ≤ n+1 := by
    unfold rows
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    exact Finset.card_image_le.trans (by simp)
  have hb : 16 * (n + (rows n).card + 1) ≤ 192 := by omega
  have he : 3*n+37 ≤ 52 := by omega
  have hl : Nat.log 2 ((1+1)*(79999+1)) + 1 ≤ 18 := by
    exact Nat.log_lt_of_lt_pow (by decide) (by decide)
  refine power_cast_bound
    ((16 * (n + (rows n).card + 1)) ^ (3 * n + 37) * (79999 + 1) ^ 4 *
    (Nat.log 2 ((1 + 1) * (79999 + 1)) + 1) ^ 3) exponent ?_
  exact Nat.mul_le_mul (Nat.mul_le_mul
    ((Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by decide) he))
    (le_refl _)) (Nat.pow_le_pow_left hl 3)

private theorem log2_lower : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  norm_num at h
  exact h

private theorem large_aux {q : ℝ} {b h : ℕ} (hq : q ≤ (b : ℝ))
    (hh : dyadic (6*b) < h) :
    q * (1 + (Real.log 2 + Real.log 3)) ≤ Real.log (h : ℝ) := by
  have hl : Real.log 3 ≤ 2 * Real.log 2 := by
    have h3 := Real.log_le_log (by norm_num : (0 : ℝ) < 3)
      (by norm_num : (3 : ℝ) ≤ 2 ^ (2 : ℕ))
    rw [Real.log_pow, Nat.cast_ofNat] at h3
    exact h3
  have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have h3 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
  have hc : (2 : ℝ) ^ (6*b) ≤ (h : ℝ) := (power_cast_bound _ _ (le_refl _)).trans (Nat.cast_le.mpr hh.le)
  calc
    _ ≤ (b : ℝ) * (6 * Real.log 2) :=
      mul_le_mul hq (by linarith [log2_lower]) (by positivity) (Nat.cast_nonneg b)
    _ = Real.log ((2 : ℝ) ^ (6*b)) := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
      ring
    _ ≤ _ := Real.log_le_log (pow_pos (by norm_num) _) hc

theorem large_real (n H : ℕ) (_h : 2 ≤ n) (h' : n ≤ 5) (hH : K < H) :
    Seat5.threshold n 79999 * (1 + (Real.log 2 + Real.log 3)) ≤ Real.log (H : ℝ) :=
  large_aux (threshold_bound n h') hH

private theorem coeff_aux {u : ℝ} {m : ℕ} (hu : u ≤ (m : ℝ) * (1/2)) :
    Real.exp u ≤ ((2 ^ m : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ ≤ Real.exp (Real.log ((2 : ℝ) ^ m)) := by
      rw [Real.exp_le_exp, Real.log_pow]
      exact hu.trans (mul_le_mul_of_nonneg_left log2_lower (Nat.cast_nonneg _))
    _ = _ := Real.exp_log (pow_pos (by norm_num) _)

theorem coefficient_real (n : ℕ) (_h : 2 ≤ n) (h' : n ≤ 5) :
    Real.exp (4 ^ n * (n + 1 : ℝ) ^ 2) ≤ (A : ℝ) := by
  apply coeff_aux (m := 73728)
  have hn : (n : ℝ) ≤ 5 := by exact_mod_cast h'
  calc
    _ ≤ (4 : ℝ) ^ 5 * (5 + 1 : ℝ)^2 :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) h')
        (pow_le_pow_left₀ (by positivity) (add_le_add_left hn _) _) (by positivity) (by positivity)
    _ ≤ _ := by norm_num
end Seat5

#print axioms Seat5.B_large
#print axioms Seat5.small_real
#print axioms Seat5.large_real
#print axioms Seat5.coefficient_real
