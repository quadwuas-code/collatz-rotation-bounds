import CollatzLib.PolePrimitives
namespace CollatzLib.CycleShape.Pole
open MeasureTheory Set
open scoped Interval
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

private theorem form_lr_sign (n:ℕ): (∀x∈Icc (2:ℝ) 3,form n x≤0) ∧
    (∀x∈Icc (3:ℝ) 4,0≤form n x) :=by
  constructor
  · intro x h;unfold form
    have even:Even (2*n):=⟨n,by omega⟩
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (even.pow_nonneg _) (by have:=h.2;linarith)) (by have:=h.1;linarith)
  · intro x h;unfold form
    have even:Even (2*n):=⟨n,by omega⟩
    exact div_nonneg (mul_nonneg (even.pow_nonneg _) (by have:=h.1;linarith)) (by have:=h.1;linarith)

theorem area_signs (n:ℕ):area n 2 3≤0 ∧ 0≤area n 3 4:=by
  have p:(0:ℝ)≤common n:=by positivity
  constructor
  · have neg0:0≤∫x in (2:ℝ)..(3:ℝ),-(form n x):=
      intervalIntegral.integral_nonneg (by norm_num) (fun x h=>neg_nonneg.mpr (form_lr_sign n |>.1 x h))
    rw [intervalIntegral.integral_neg] at neg0
    exact mul_nonpos_of_nonneg_of_nonpos p (neg_nonneg.mp neg0)
  · exact mul_nonneg p (intervalIntegral.integral_nonneg (by norm_num) (fun x h=>form_lr_sign n |>.2 x h))

private theorem form_bound (n:ℕ){x:ℝ}(low:2≤x)(hi:x≤4): |form n x|≤(1/288:ℝ)^(2*n):=by
  have xp:0<x:=by linarith
  have t:|x-3|≤x:=abs_le.mpr ⟨by linarith,by linarith⟩
  rw [form,abs_div,abs_mul,abs_pow,abs_of_pos xp]
  have z:=mul_le_mul_of_nonneg_left t (show 0≤|kernel x|^(2*n) by positivity)
  have w:|kernel x|^(2*n)*|x-3|/x≤|kernel x|^(2*n):=(div_le_iff₀ xp).mpr z
  exact w.trans (pow_le_pow_left₀ (abs_nonneg _) (kernel_cap low hi) _)

theorem single_area_cap (n:ℕ){i:ℕ}(lo:2≤ i)(hi:i≤3):
    |area n i (i+1)|≤4*(8/9:ℝ)^(2*n):=by
  have left:(2:ℝ)≤ i:=by exact_mod_cast lo
  have right:(i:ℝ)+1≤4:=by exact_mod_cast (show i+1≤4 by omega)
  have base:‖∫x in (i:ℝ)..((i:ℝ)+1),form n x‖≤(1/288:ℝ)^(2*n)*|((i:ℝ)+1)-i|:=by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x mem
    rw [uIoc_of_le (by linarith)] at mem
    simpa only [Real.norm_eq_abs] using (form_bound n (by have:=mem.1;linarith) (by have:=mem.2;linarith))
  have cap:|∫x in (i:ℝ)..((i:ℝ)+1),form n x|≤(1/288:ℝ)^(2*n) :=by
    simpa only [Real.norm_eq_abs,add_sub_cancel_left,abs_one,mul_one] using base
  have common_le:(common n:ℝ)≤4^(8*n+1):=by exact_mod_cast lcmUpto_four_bound (8*n+1)
  unfold area
  rw [Nat.cast_add,Nat.cast_one,abs_mul,abs_of_nonneg (show (0:ℝ)≤common n by positivity)]
  calc
    _≤4^(8*n+1)*(1/288:ℝ)^(2*n):=mul_le_mul common_le cap (abs_nonneg _) (by positivity)
    _=4*(8/9:ℝ)^(2*n):=by rw [pow_add,pow_one,show 8*n=4*(2*n) by omega,pow_mul,mul_comm _ (4:ℝ),mul_assoc,←mul_pow];norm_num

theorem residue_magnitude (n:ℕ):-(residue n:ℝ)≤2^(52*n+4):=by
  have sg:(-1:ℤ)^(8*n)=1:=by
    rw [show 8*n=2*(4*n) by omega,pow_mul];norm_num
  have d:(common n:ℝ)≤4^(8*n+1):=by exact_mod_cast lcmUpto_four_bound (8*n+1)
  have c:((coeffPoly n).coeff (8*n):ℝ)≤4*244800^(2*n):=by
    exact_mod_cast coeff_bound n (8*n) (by omega)
  have u:((244800:ℝ)^(2*n))≤(2^18:ℝ)^(2*n):=pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have cv:((coeffPoly n).coeff (8*n):ℝ)≤4*(2^18:ℝ)^(2*n):=
    c.trans (mul_le_mul_of_nonneg_left u (by norm_num))
  unfold residue signedCoeff
  rw [sg,one_mul,Int.cast_mul,Int.cast_natCast,Int.cast_neg,Int.cast_natCast,mul_neg,neg_neg]
  calc
    _≤4^(8*n+1)*(4*(2^18:ℝ)^(2*n)):=mul_le_mul d cv (by positivity) (by positivity)
    _=2^(52*n+4):=by
      rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,←pow_mul,←pow_add,←pow_add]
      congr 1;omega
end CollatzLib.CycleShape.Pole
