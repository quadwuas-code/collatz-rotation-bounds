import CollatzLib.FiveRunGcd
import CollatzLib.FiveRunIdentity
namespace CollatzLib.CycleShape.FiveRuns
open Collatz
def signedMagnitude (z:ℤ)(n:Nat):ℤ:=if 0≤z then n else -(n:ℤ)
theorem signed_mag_abs (z:ℤ)(n:Nat):(signedMagnitude z n).natAbs=n:=by by_cases eq:0≤z <;> simp [signedMagnitude,eq]
theorem signed_scale {z:ℤ}{d:Nat}(dv:d∣z.natAbs):
    (d:ℤ)*signedMagnitude z (z.natAbs/d)=z:=by
  have abs:d*(z.natAbs/d)=z.natAbs:=Nat.mul_div_cancel' dv
  have eq:(d:ℤ)*((z.natAbs/d:Nat):ℤ)=(z.natAbs:ℤ):=by exact_mod_cast abs
  by_cases zp:0≤z
  · rw [signedMagnitude,if_pos zp,eq,Int.natAbs_of_nonneg zp]
  · rw [signedMagnitude,if_neg zp,mul_neg,eq];cases z <;> simp_all <;> omega

namespace Circuit
variable {a b m:Nat}
theorem normalized_identity (c:Circuit a b m)(j:Nat)(j5:j<5)(t:Nat)(t2:t≤1):
    let p:=c.pane j;let n:=c.pane ((j+1)%5)
    let u:=start n t;let d:=content p.q.natAbs n.q.natAbs u
    let g:=signedMagnitude p.q (p.q.natAbs/d)
    let h:=signedMagnitude n.q (n.q.natAbs/d)
    let U:ℤ:=(u/d:Nat)
    (3:ℤ)^p.len*g-2^(extra p (1-t)+n.fee)*h-2^p.dy*U+2^p.dx*U=0:=by
  let p:=c.pane j;let n:=c.pane ((j+1)%5)
  let u:=start n t;let d:=content p.q.natAbs n.q.natAbs u
  have up:0<u:=by have o:=start_odd n t;dsimp only [u];omega
  obtain ⟨dp,dg,dh,du,_⟩:=primitive_base p.q.natAbs n.q.natAbs u up
  let g:=signedMagnitude p.q (p.q.natAbs/d);let h:=signedMagnitude n.q (n.q.natAbs/d);let U:ℤ:=(u/d:Nat)
  have eg:(d:ℤ)*g=p.q:=signed_scale dg;have eh:(d:ℤ)*h=n.q:=signed_scale dh
  have eu:(d:ℤ)*U=(u:ℤ):=by dsimp only [U];have h:d*(u/d)=u:=Nat.mul_div_cancel' du;exact_mod_cast h
  have nz:(d:ℤ)≠0:=by exact_mod_cast dp.ne'
  have raw:=c.four_terms j j5 t t2
  change (3:ℤ)^p.len*p.q-2^(extra p (1-t)+n.fee)*n.q-2^p.dy*(u:ℤ)+2^p.dx*(u:ℤ)=0 at raw
  change (3:ℤ)^p.len*g-2^(extra p (1-t)+n.fee)*h-2^p.dy*U+2^p.dx*U=0
  have scaled:(d:ℤ)*(3^p.len*g-2^(extra p (1-t)+n.fee)*h-2^p.dy*U+2^p.dx*U)=0:=by
    calc _=3^p.len*((d:ℤ)*g)-2^(extra p (1-t)+n.fee)*((d:ℤ)*h)-2^p.dy*((d:ℤ)*U)+2^p.dx*((d:ℤ)*U):=by ring
         _=0:=by rw [eg,eh,eu,raw]
  exact (mul_eq_zero.mp scaled).resolve_left nz
end Circuit
end CollatzLib.CycleShape.FiveRuns
