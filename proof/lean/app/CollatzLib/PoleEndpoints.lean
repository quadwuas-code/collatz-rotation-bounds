import CollatzLib.PoleCoefficients
import CollatzLib.PoleDenominator
namespace CollatzLib.CycleShape.Pole
open Polynomial MeasureTheory Set
open scoped Interval
noncomputable def signedCoeff (n j:ℕ):ℤ:=-((-1:ℤ)^j*(coeffPoly n).coeff j)
def grade (n j:ℕ):ℤ:=(j:ℤ)-(8*n:ℕ)
noncomputable def common (n:ℕ):ℕ:=(8*n+1).lcmUpto
noncomputable def residue (n:ℕ):ℤ:=(common n:ℤ)*signedCoeff n (8*n)

private theorem lcm_div {d H:ℕ} (dp:0< d) (hi:d ≤ H):d∣H.lcmUpto:=by
  exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr ⟨dp,hi⟩)

private theorem neg_dvd {n j y:ℕ} (le:j ≤ 8*n) (yd:y∣12):(y:ℤ)^(8*n-j)∣signedCoeff n j:=by
  have d:=dvd_trans (pow_dvd_pow_of_dvd yd _) (negative_clears n j le)
  have i:(y:ℤ)^(8*n-j)∣((coeffPoly n).coeff j:ℤ):=by exact_mod_cast d
  exact dvd_neg.mpr (dvd_mul_of_dvd_right i _)

theorem endpoint_integer {n j y:ℕ} (yh:0< y) (yd:y∣12) (jb:j ≤ 16*n+1) (ne:j≠8*n):
    ∃z:ℤ,(common n:ℝ)*(signedCoeff n j:ℝ)*(y:ℝ)^grade n j/(grade n j:ℝ)=(z:ℝ):=by
  have yp:(0:ℝ)< y:=by exact_mod_cast yh
  by_cases lt:8*n< j
  · let d:=j-8*n
    have ds:grade n j=(d:ℤ):=by unfold grade d;omega
    obtain ⟨k,eq⟩:=lcm_div (d:=d) (H:=8*n+1) (by dsimp [d];omega) (by dsimp [d];omega)
    change common n=d*k at eq
    refine ⟨(k:ℤ)*signedCoeff n j*(y:ℤ)^d,?_⟩
    rw [eq,ds,zpow_natCast];push_cast
    field_simp [show (d:ℝ)≠0 by exact_mod_cast (show d≠0 by dsimp [d];omega)] <;> ring
  · let d:=8*n-j
    have ds:grade n j=-(d:ℤ):=by unfold grade d;omega
    obtain ⟨k,eq⟩:=lcm_div (d:=d) (H:=8*n+1) (by dsimp [d];omega) (by dsimp [d];omega)
    change common n=d*k at eq
    obtain ⟨v,vv⟩:=neg_dvd (n:=n) (j:=j) (by omega) yd
    change signedCoeff n j=(y:ℤ)^d*v at vv
    refine ⟨-((k:ℤ)*v),?_⟩
    rw [eq,vv,ds,zpow_neg,zpow_natCast];push_cast
    field_simp [ne_of_gt yp,show (d:ℝ)≠0 by exact_mod_cast (show d≠0 by dsimp [d];omega)] <;> ring


end CollatzLib.CycleShape.Pole
