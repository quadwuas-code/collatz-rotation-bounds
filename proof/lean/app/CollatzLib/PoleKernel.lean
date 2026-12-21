import CollatzLib.PoleGrid
namespace CollatzLib.CycleShape.Pole
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
noncomputable def kernel (x:ℝ):ℝ:=(x-2)^2*(x-3)^3*(x-4)^2*(5*x-12)/x^4
private theorem cell_abs {z:ℝ}{k:ℕ} (lo:(k:ℝ) ≤ z) (hi:z ≤ k+1) (s h:ℕ):
    |s*z-h| ≤ (cap s k h:ℕ):=by
  unfold cap
  have diff:|(s*k:ℕ)- (h:ℝ)|=(max (s*k-h) (h-s*k):ℕ):=by
    rcases le_total h (s*k) with le|le
    · rw [Nat.sub_eq_zero_of_le le,max_zero,Nat.cast_sub le,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le))]
    · rw [Nat.sub_eq_zero_of_le le,zero_max,Nat.cast_sub le,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast le))];ring
  have p:|s*(z-k)| ≤ s:=by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr lo))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show z-k ≤ 1 by linarith) (show 0 ≤ (s:ℝ) by positivity)
  rw [Nat.cast_add]
  calc
    _ = |((s*k:ℕ):ℝ)-h+s*(z-k)|:=by push_cast;ring_nf
    _ ≤ _:= (abs_add_le ..).trans (add_le_add diff.le p)

theorem kernel_cap {x:ℝ} (lo:2 ≤ x) (hi:x ≤ 4): |kernel x| ≤ 1/288:=by
  let k:=⌊512*x⌋₊
  have nn:0 ≤ 512*x:=by linarith
  have kl:(k:ℝ) ≤ 512*x:=Nat.floor_le nn
  have ku:512*x< k+1:=Nat.lt_floor_add_one _
  have l:1024 ≤ k:=by
    by_contra! no
    have lownat:k ≤ 1023:=by omega
    have lowreal:(k:ℝ) ≤ 1023:=by exact_mod_cast lownat
    linarith
  have u:k ≤ 2048:=by exact_mod_cast (show (k:ℝ) ≤ 2048 by linarith)
  have grid:=List.all_eq_true.mp caps_ok (k-1024) (List.mem_range.mpr (by omega))
  have num:=of_decide_eq_true grid
  try dsimp only at num
  rw [show 1024+(k-1024)=k by omega] at num
  obtain ⟨a,b,c,d⟩:=show
      |512*x-1024| ≤ (cap 1 k 1024:ℕ) ∧ |512*x-1536| ≤ (cap 1 k 1536:ℕ) ∧
      |512*x-2048| ≤ (cap 1 k 2048:ℕ) ∧ |5*(512*x)-6144| ≤ (cap 5 k 6144:ℕ) from
    ⟨by simpa using cell_abs kl ku.le 1 1024,by simpa using cell_abs kl ku.le 1 1536,
     by simpa using cell_abs kl ku.le 1 2048,by simpa using cell_abs kl ku.le 5 6144⟩
  have p:288*|512*x-1024|^2*|512*x-1536|^3*|512*x-2048|^2*|5*(512*x)-6144| ≤ (512:ℝ)^4*(512*x)^4:=by
    calc
      _ ≤ (288:ℝ)*(cap 1 k 1024:ℕ)^2*(cap 1 k 1536:ℕ)^3*(cap 1 k 2048:ℕ)^2*(cap 5 k 6144:ℕ):=by gcongr
      _ ≤ (512:ℝ)^4*(k:ℝ)^4:=by exact_mod_cast num
      _ ≤ _:=by gcongr
  have e1:512*x-1024=512*(x-2):=by ring
  have e2:512*x-1536=512*(x-3):=by ring
  have e3:512*x-2048=512*(x-4):=by ring
  have e4:5*(512*x)-6144=512*(5*x-12):=by ring
  rw [e1,e2,e3,e4] at p
  simp only [abs_mul,abs_of_pos (show (0:ℝ)< 512 by norm_num),mul_pow] at p
  unfold kernel
  rw [abs_div,abs_of_nonneg (by positivity:0 ≤ x^4)]
  simp only [abs_mul,abs_pow]
  apply (div_le_iff₀ (by positivity:0< x^4)).mpr
  nlinarith only [p]

end CollatzLib.CycleShape.Pole
