import CollatzLib.FiveRunOutput
import CollatzLib.WindowGlue
namespace CollatzLib.CycleShape.FiveRuns
open Window
theorem singleton_pick {x z:ℤ}{k:Nat}(h:Selection [x] k z):
    (k=0 ∧ z=0) ∨ (k=1 ∧ z=x):=by
  rcases split_front h with h|⟨n,t,p,kn,zt⟩
  · cases h;exact Or.inl ⟨rfl,rfl⟩
  · cases p;right;constructor <;> omega
theorem double_pick {x y z:ℤ}{k:Nat}(h:Selection [x,y] k z):
    (k=0 ∧ z=0) ∨ (k=1 ∧ z=x) ∨ (k=1 ∧ z=y) ∨ (k=2 ∧ z=x+y):=by
  rcases split_front h with h|⟨n,t,p,kn,zt⟩
  · rcases singleton_pick h with a|b <;> omega
  · rcases singleton_pick p with a|b <;> omega
theorem clean_three {A E F:ℤ}(za:A≠0)(ze:E≠0)(zf:F≠0)(ae:A+E≠0)(af:A+F≠0)(ef:E+F≠0)(all:A+E+F≠0):
    Clean [A,E,F]:=by
  intro k kp sel
  rcases split_front sel with h|⟨n,t,p,kn,zt⟩
  · rcases double_pick h with a|b|c|d <;> omega
  · rcases double_pick p with a|b|c|d <;> omega

namespace Circuit.Witness
theorem clean_signed {a:Nat}(W:Circuit.Witness a):
    ∃A B E F:ℤ,A+B+E+F=0 ∧ Clean [A,E,F] ∧
    A.natAbs=3^W.L*W.g ∧ B.natAbs=2^W.F*W.h ∧ E.natAbs=2^W.K*W.u ∧ F.natAbs=W.u:=by
  obtain ⟨v,w,e,vg,wh,ue,eq⟩:=W.signed
  obtain ⟨gp,hp,up⟩:=W.positive;obtain ⟨lp,kp,uc⟩:=W.coefficients
  let A:ℤ:=3^W.L*v;let B:ℤ:= -(2^W.F*w);let E:ℤ:=e*2^W.K*W.u;let F:ℤ:= -e*W.u
  have an:A.natAbs=3^W.L*W.g:=by dsimp only [A];rw [Int.natAbs_mul,Int.natAbs_pow,vg];rfl
  have bn:B.natAbs=2^W.F*W.h:=by dsimp only [B];rw [Int.natAbs_neg,Int.natAbs_mul,Int.natAbs_pow,wh];rfl
  have en:E.natAbs=2^W.K*W.u:=by dsimp only [E];rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,ue,one_mul,Int.natAbs_natCast];rfl
  have fn:F.natAbs=W.u:=by dsimp only [F];rw [Int.natAbs_mul,Int.natAbs_neg,ue,one_mul,Int.natAbs_natCast]
  have total:A+B+E+F=0:=by dsimp only [A,B,E,F];linear_combination eq
  have za:A≠0:=Int.natAbs_pos.mp (an ▸ Nat.mul_pos (Nat.pow_pos (by decide)) gp)
  have zb:B≠0:=Int.natAbs_pos.mp (bn ▸ Nat.mul_pos (Nat.pow_pos (by decide)) hp)
  have ze:E≠0:=Int.natAbs_pos.mp (en ▸ Nat.mul_pos (Nat.two_pow_pos _) up)
  have zf:F≠0:=Int.natAbs_pos.mp (fn ▸ up)
  have d:(3:ℤ)∣A:=dvd_mul_of_dvd_left (dvd_pow_self 3 lp.ne') _
  have ne:¬(3:ℤ)∣E:=by
    intro dv
    obtain ⟨z,sz⟩:=dv
    have dt:=congrArg Int.natAbs sz;rw [en,Int.natAbs_mul] at dt
    exact Circuit.end_mod3 uc W.K ⟨_,dt⟩
  have nf:¬(3:ℤ)∣F:=by
    intro dv;obtain ⟨z,sz⟩:=dv
    have dt:=congrArg Int.natAbs sz;rw [fn,Int.natAbs_mul] at dt
    have u3:¬3∣W.u:=by simpa using Circuit.end_mod3 uc 0
    exact u3 ⟨_,dt⟩
  have ae:A+E≠0:=by
    intro z;apply ne
    have res:E= -A:=by omega
    rw [res];exact dvd_neg.mpr d
  have af:A+F≠0:=by
    intro z;apply nf
    have res:F= -A:=by omega
    rw [res];exact dvd_neg.mpr d
  have ef:E+F≠0:=by
    intro z;have eq:E= -F:=by omega
    have hz:=congrArg Int.natAbs eq;rw [Int.natAbs_neg,en,fn] at hz
    have one:1 < (2:Nat)^W.K:=Nat.one_lt_pow kp.ne' (by decide)
    have bad:W.u < 2^W.K*W.u:=by simpa using Nat.mul_lt_mul_of_pos_right one up
    omega
  exact ⟨A,B,E,F,total,clean_three za ze zf ae af ef (by omega),an,bn,en,fn⟩
end Circuit.Witness
end CollatzLib.CycleShape.FiveRuns
