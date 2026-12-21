import CollatzLib.FiveRunPanel
namespace CollatzLib.CycleShape.FiveRuns
open Collatz RankRate

namespace Panel
noncomputable def q (p:Panel):ℤ:=Classical.choose p.signed
theorem qspec (p:Panel):(p.y:ℤ)-p.x=2^p.fee*p.q ∧
    3^p.len*p.q=2^p.dy*(p.Y:ℤ)-2^p.dx*(p.X:ℤ):=Classical.choose_spec p.signed
theorem q_ne (p:Panel)(ne:p.x≠p.y):p.q≠0:=by
  intro z;have eq:=p.qspec.1;rw [z,Int.mul_zero] at eq;omega
theorem max_gap (p:Panel)(ne:p.x≠p.y):2^p.fee*p.q.natAbs ≤ max p.x p.y:=by
  have h:=congrArg Int.natAbs p.qspec.1
  rw [Int.natAbs_mul,Int.natAbs_pow] at h
  change ((p.y:ℤ)-p.x).natAbs=2^p.fee*p.q.natAbs at h
  rw [←h]
  rcases le_total p.x p.y with l|l
  · have eq:(p.y:ℤ)-p.x=(p.y-p.x:Nat):=by omega
    rw [eq,Int.natAbs_natCast];omega
  · have eq:(p.y:ℤ)-p.x= -(p.x-p.y:Nat):=by omega
    rw [eq,Int.natAbs_neg,Int.natAbs_natCast];omega
theorem other_one (p:Panel):p.dx+p.dy=max p.dx p.dy:=by
  rcases p.extras with ⟨h,_⟩|⟨_,h⟩ <;> simp [h]
theorem Xcop (p:Panel):p.X.Coprime 6:=by
  let v:=hopIter p.pre p.x
  have ox:p.X%2=1:=(hop_bridge p.len p.x p.ox).2.2.1
  have eq:2^p.ex*p.X=3*v+1:=by dsimp only [Panel.X,Panel.len];rw [(hop_chain ..).1];exact (hop_factor v).1.symm
  have three:¬3∣p.X:=by
    intro d
    have w:3∣2^p.ex*p.X:=dvd_mul_of_dvd_right d _
    rw [eq] at w;omega
  have two:¬2∣p.X:=by omega
  have c2:p.X.Coprime 2:=(Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr two |>.symm
  have c3:p.X.Coprime 3:=(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr three |>.symm
  exact c2.mul_right c3
theorem Ycop (p:Panel):p.Y.Coprime 6:=by
  let q:Panel:=⟨p.y,p.x,p.pre,p.oy,p.ox,p.same.symm,p.last.symm⟩
  exact q.Xcop
end Panel

theorem height_nonneg {x:Nat}(xp:0<x):0≤height x:=by
  apply div_nonneg (Real.log_nonneg (by exact_mod_cast xp : (1:ℝ)≤x)) (Real.log_nonneg (by norm_num))
theorem height_mono {x y:Nat}(xp:0<x)(xy:x≤y):height x≤height y:=by
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num));apply Real.log_le_log <;> exact_mod_cast ‹_›
theorem height_pow2 {x:Nat}(xp:0<x)(f:Nat):height (2^f*x)=f+height x:=by
  have pos:0<(x:ℝ):=by exact_mod_cast xp
  have l:=Real.log_pos (by norm_num:(1:ℝ)<2)
  dsimp only [height];push_cast
  rw [Real.log_mul (by positivity) pos.ne',Real.log_pow];field_simp
theorem p_height_toll (p:Panel)(ne:p.x≠p.y):
    (p.fee:ℝ)+height p.q.natAbs≤height p.x ∨ (p.fee:ℝ)+height p.q.natAbs≤height p.y:=by
  have pos:0<p.q.natAbs:=Int.natAbs_pos.mpr (p.q_ne ne)
  have toll:=height_mono (Nat.mul_pos (Nat.two_pow_pos _) pos) (p.max_gap ne)
  rw [height_pow2 pos] at toll
  rcases le_total p.x p.y with h|h
  · exact Or.inr ((max_eq_right h) ▸ toll)
  · exact Or.inl ((max_eq_left h) ▸ toll)
end CollatzLib.CycleShape.FiveRuns
