import CollatzLib.PoleEstimates
namespace CollatzLib.CycleShape.Pole
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

private theorem combo_log (a b:ℕ) (ab:a≤b) (ba:b≤2*a):
    (b:ℝ)*Real.log 2-a*Real.log 3 =
      (b-a:ℕ)*Real.log (4/3)-(2*a-b:ℕ)*Real.log (3/2):=by
  rw [Nat.cast_sub ab,Nat.cast_sub ba,Nat.cast_mul,Nat.cast_ofNat,
    Real.log_div (by norm_num) (by norm_num),Real.log_div (by norm_num) (by norm_num),
    show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast;ring

private theorem error_small {a k:ℕ}(size:a≤2^k):
    (a:ℝ)*(4*(8/9:ℝ)^(2*(3*(k+4))))<1/2:=by
  have e:(8/9:ℝ)^6≤1/2:=by norm_num
  have q:=pow_le_pow_left₀ (by positivity) e (k+4)
  have b:(a:ℝ)≤2^k:=by exact_mod_cast size
  rw [show 2*(3*(k+4))=6*(k+4) by omega,pow_mul]
  have c:(a:ℝ)*(4*((8/9:ℝ)^6)^(k+4))≤2^k*(4*(1/2:ℝ)^(k+4)):=by gcongr
  apply c.trans_lt
  rw [pow_add,div_pow]
  norm_num
  field_simp
  norm_num

theorem one_pole_gap {a b k:ℕ}(ap:0<a)(ab:a≤b)(ba:b≤2*a)(size:a≤2^k)
    (pos:0<(b:ℝ)*Real.log 2-a*Real.log 3):
    1 < (2:ℝ)^(156*k+630)*((b:ℝ)*Real.log 2-a*Real.log 3):=by
  let n:=3*(k+4);let U:=b-a;let V:=2*a-b
  have us:U+V=a:=by dsimp [U,V];omega
  let Lam:=(b:ℝ)*Real.log 2-a*Real.log 3
  have l : ∃z:ℤ,area n 2 3=(residue n:ℝ)*Real.log ((3:ℝ)/2)+z :=
    area_log_integer n (i:=2) (k:=3) (by decide) (by decide) (by decide) (by decide)
  have r : ∃z:ℤ,area n 3 4=(residue n:ℝ)*Real.log ((4:ℝ)/3)+z :=
    area_log_integer n (i:=3) (k:=4) (by decide) (by decide) (by decide) (by decide)
  let p:ℤ:=Classical.choose l
  let q:ℤ:=Classical.choose r
  have pm:area n 2 3=(residue n:ℝ)*Real.log ((3:ℝ)/2)+p:=Classical.choose_spec l
  have qm:area n 3 4=(residue n:ℝ)*Real.log ((4:ℝ)/3)+q:=Classical.choose_spec r
  let E:ℝ:=U*area n 3 4-V*area n 2 3
  let D:ℤ:=(V:ℤ)*p-(U:ℤ)*q
  have eq:(residue n:ℝ)*Lam=(D:ℝ)+E:=by
    dsimp only [D,E,Lam,U,V];rw [combo_log a b ab ba,pm,qm];push_cast;ring
  have signs:=area_signs n
  have ep:0≤E:=sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity) signs.1).trans
    (mul_nonneg (by positivity) signs.2))
  have le:E≤(a:ℝ)*(4*(8/9:ℝ)^(2*n)):=by
    have s1: -area n 2 3≤4*(8/9:ℝ)^(2*n):=by
      simpa only [abs_of_nonpos signs.1] using single_area_cap n (i:=2) (by decide) (by decide)
    have s2: area n 3 4≤4*(8/9:ℝ)^(2*n):=by
      simpa only [abs_of_nonneg signs.2] using single_area_cap n (i:=3) (by decide) (by decide)
    have u:=mul_le_mul_of_nonneg_left s2 (show 0≤(U:ℝ) by positivity)
    have v:=mul_le_mul_of_nonneg_left s1 (show 0≤(V:ℝ) by positivity)
    have uvr:(U:ℝ)+V=a:=by exact_mod_cast us
    dsimp only [E];nlinarith only [u,v,congrArg (·*(4*(8/9:ℝ)^(2*n))) uvr]
  have small:E<1/2:=le.trans_lt (error_small size)
  have neg:(residue n:ℝ)<0:=by exact_mod_cast residue_strict_neg n
  have prod:=mul_neg_of_neg_of_pos neg (show 0<Lam from pos)
  have dneg:D<0:=by exact_mod_cast (show (D:ℝ)<0 by linarith only [eq,ep,prod])
  have dm:(D:ℝ)≤ -1:=by exact_mod_cast (show D≤ -1 by omega)
  have q1:1/2< -(residue n:ℝ)*Lam:=by linarith only [eq,small,dm]
  have bound:=mul_le_mul_of_nonneg_right (residue_magnitude n) (show 0≤Lam from pos.le)
  have zz:156*k+630=(52*n+4)+2:=by dsimp [n];omega
  rw [zz,pow_add]
  change 1<2^(52*n+4)*2^2*Lam
  nlinarith only [q1,bound]

end CollatzLib.CycleShape.Pole
