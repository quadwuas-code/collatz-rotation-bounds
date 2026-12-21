import CollatzLib.FiveRunClean
import CollatzLib.FiveRunWitnesses
namespace CollatzLib.CycleShape.FiveRuns
/-- Candidate external interface: the appropriate four-term case of
Evertse's published corollary. This definition does not assume the
theorem. A strict Collatz verdict does not and cannot depend on it. -/
def FourTermBound:Prop:=∃K:Nat,∀A B E F:ℤ,
  A+B+E+F=0→Window.Clean [A,E,F]→A≠0→B≠0→E≠0→F≠0→
  (((A.natAbs.gcd B.natAbs).gcd E.natAbs).gcd F.natAbs)=1→
  (∀r s t z:Nat,r.Coprime 6→s.Coprime 6→t.Coprime 6→z.Coprime 6→
    r∣A.natAbs→s∣B.natAbs→t∣E.natAbs→z∣F.natAbs→
    (r*s*t*z)^10000 < (max A.natAbs (max B.natAbs (max E.natAbs F.natAbs)))^9999)→
  max A.natAbs (max B.natAbs (max E.natAbs F.natAbs)) ≤ K

theorem external_period_cap (ev:FourTermBound):∃N:Nat,∀a:Nat,Nonempty (Circuit.Witness a)→a<N:=by
  obtain ⟨K,bound⟩:=ev
  refine ⟨1000*(K.log2+1),?_⟩
  intro a wa;obtain ⟨W⟩:=wa
  obtain ⟨A,B,E,F,total,clean,am,bm,em,fm⟩:=W.clean_signed
  have up:=W.positive.2.2
  have gt:F.natAbs ≤ E.natAbs:=by
    rw [fm,em];simpa using Nat.mul_le_mul_right W.u (show 1≤2^W.K from Nat.two_pow_pos _)
  let H:=tubeHeight W.L W.F W.K W.g W.h W.u
  have ht:max A.natAbs (max B.natAbs (max E.natAbs F.natAbs))=H:=by
    rw [max_eq_left gt,am,bm,em];rfl
  have nz {v:ℤ}{j:Nat}(eq:v.natAbs=j)(jp:0<j):v≠0:=Int.natAbs_pos.mp (eq ▸ jp)
  have grd:(((A.natAbs.gcd B.natAbs).gcd E.natAbs).gcd F.natAbs)=1:=by
    rw [am,bm,em,fm]
    calc _=((3^W.L*W.g).gcd (2^W.F*W.h)).gcd ((2^W.K*W.u).gcd W.u):=Nat.gcd_assoc ..
         _=((3^W.L*W.g).gcd (2^W.F*W.h)).gcd (W.u.gcd (2^W.K*W.u)):=by rw [Nat.gcd_comm (2^W.K*W.u)]
         _=1:=by rw [←Nat.gcd_assoc];exact W.primitive
  have hh:=bound A B E F total clean (nz am (Nat.mul_pos (Nat.pow_pos (by decide:0<3)) W.positive.1))
    (nz bm (Nat.mul_pos (Nat.two_pow_pos _) W.positive.2.1)) (nz em (Nat.mul_pos (Nat.two_pow_pos _) up)) (nz fm up) grd
  have Hcap:H ≤ K:=by
    rw [←ht];apply hh
    intro r s t z rc sc tc zc rd sd td zd
    rw [am] at rd;rw [bm] at sd;rw [em] at td;rw [fm] at zd
    rw [ht,show r*s*t*z=r*s*z*t by ring]
    exact W.saving r s z t rc sc zc tc rd sd zd td
  exact period_from_height W.unbounded Hcap
end CollatzLib.CycleShape.FiveRuns
