import CollatzLib.FiveRunExp
import CollatzLib.FiveRunUpper
import CollatzLib.FiveRunRough
import CollatzLib.FiveRunIdentity
import CollatzLib.FiveRunSigns
namespace CollatzLib.CycleShape.FiveRuns
open Collatz
namespace Circuit
variable {a b m:Nat}

structure Witness (a:Nat) where
  L:Nat
  F:Nat
  K:Nat
  g:Nat
  h:Nat
  u:Nat
  positive:0<g ∧ 0<h ∧ 0<u
  coefficients:0<L ∧ 0<K ∧ u.Coprime 6
  signed:∃v w e:ℤ,v.natAbs=g ∧ w.natAbs=h ∧ e.natAbs=1 ∧
    (3:ℤ)^L*v-2^F*w+e*((2^K-1)*(u:ℤ))=0
  primitive:(((3^L*g).gcd (2^F*h)).gcd u).gcd (2^K*u)=1
  unbounded:2^a < (tubeHeight L F K g h u)^1000
  saving:∀r s t z:Nat,r.Coprime 6→s.Coprime 6→t.Coprime 6→z.Coprime 6→
    r∣3^L*g→s∣2^F*h→t∣u→z∣2^K*u→(r*s*t*z)^10000 < (tubeHeight L F K g h u)^9999

theorem normalized_witness (c:Circuit a b m)(mp:0 < m)(cap:m ≤ 2^a)(bc:b ≤ 2*a)
    (small:c.SmallEndpoint):Nonempty (Witness a):=by
  obtain ⟨j,j5,t,t2,sv⟩:=c.integer_saving small
  let p:=c.pane j;let k:=(j+1)%5;let n:=c.pane k;let u:=start n t
  let L:=p.len;let F:=extra p (1-t)+n.fee;let K:=p.dx+p.dy;let g:=p.q.natAbs;let h:=n.q.natAbs
  have kd:k<5:=Nat.mod_lt _ (by decide)
  have gp:0<g:=Int.natAbs_pos.mpr (p.q_ne (c.sep j j5))
  have hp:0<h:=Int.natAbs_pos.mpr (n.q_ne (c.sep k kd))
  have up:0<u:=by have z:=start_odd n t;dsimp only [u];omega
  have cop:u.Coprime 6:=c.end_coprime j j5 t
  let d:=content g h u;let G:=g/d;let H:=h/d;let U:=u/d
  have raw:tubeHeight L F K g h u ≤ 2^(10*a):=c.raw_height_bound mp cap bc j j5 t t2
  have norm:=tube_normalize gp hp up raw sv
  obtain ⟨dp,dg,dh,du,_⟩:=primitive_base g h u up
  have pos {x:Nat}(xp:0 < x)(xd:d∣x):0 < x/d:=by
    have eq:=Nat.mul_div_cancel' xd
    by_contra! no;rw [Nat.eq_zero_of_le_zero no,Nat.mul_zero] at eq;omega
  have GP:0<G:=pos gp dg;have HP:0<H:=pos hp dh;have UP:0<U:=pos up du
  have uc:U.Coprime 6:=cop.of_dvd_left ⟨d,by dsimp only [U];rw [Nat.mul_comm];exact (Nat.mul_div_cancel' du).symm⟩
  have lp:0<L:=Nat.succ_pos _
  have ep:0<K:=by dsimp only [K];rcases p.extras with ⟨h1,h2⟩|⟨h1,h2⟩ <;> omega
  refine ⟨⟨L,F,K,G,H,U,⟨GP,HP,UP⟩,⟨lp,ep,uc⟩,?_,tube_primitive up cop,norm.1,?_⟩⟩
  · let v:=signedMagnitude p.q G;let w:=signedMagnitude n.q H
    have id:=c.normalized_identity j j5 t t2
    change (3:ℤ)^L*v-2^F*w-2^p.dy*(U:ℤ)+2^p.dx*(U:ℤ)=0 at id
    rcases p.extras with ⟨dx,dy⟩|⟨dx,dy⟩
    · refine ⟨v,w,-1,signed_mag_abs ..,signed_mag_abs ..,rfl,?_⟩
      dsimp only [K];rw [dx,pow_zero,one_mul] at id;rw [dx,Nat.zero_add];linear_combination id
    · refine ⟨v,w,1,signed_mag_abs ..,signed_mag_abs ..,rfl,?_⟩
      dsimp only [K];rw [dy,pow_zero,one_mul] at id;rw [dy,Nat.add_zero];linear_combination id
  · intro r s t z rc sc tc zc rd sd td zd
    exact (Nat.pow_le_pow_left (all_roughs GP HP UP rc sc tc zc rd sd td zd) _).trans_lt norm.2

end Circuit
end CollatzLib.CycleShape.FiveRuns
