import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Grind

namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

private theorem commutePower (x y z:Nat):(x^y)^z=(x^z)^y:=by
  rw [←Nat.pow_mul,Nat.mul_comm y z,Nat.pow_mul]

theorem affine_open_bracket {a b G V p q u v:Nat}
    (qp:0<q)(ap:0<a)(gap:3^a<2^b)(up:2^b*G^a≤V^a)
    (lo:2^p≤3^q)(hi:V^v<2^u*G^v):
    p*a<q*b ∧ v*b<u*a:=by
  constructor
  · by_cases no:q*b≤p*a
    · have r:(3^q)^a<2^(q*b):=by
        rw [Nat.mul_comm q b,Nat.pow_mul,commutePower 3 q a]
        exact Nat.pow_lt_pow_left gap (by omega:q≠0)
      have s:2^(p*a)≤(3^q)^a:=by rw [Nat.pow_mul];exact Nat.pow_le_pow_left lo a
      have t:=Nat.pow_le_pow_right (by decide:0<2) no
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans t s)) r)
    · omega
  · by_cases no:u*a≤v*b
    · have s:=Nat.pow_le_pow_left up v
      have g:=Nat.pow_lt_pow_left hi (by omega:a≠0)
      rw [Nat.mul_pow,commutePower G a v,commutePower V a v] at s
      rw [Nat.mul_pow] at g
      have z:(2^b)^v<(2^u)^a:=Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt s g)
      rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm b v] at z
      exact False.elim ((Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide:0<2) no)) z)
    · omega

theorem farey_positive_coordinates {a b p q u v:Nat}
    (low:p*a<q*b)(high:v*b<u*a)(det:u*q=p*v+1) :
    let I:=u*a-v*b
    let J:=q*b-p*a
    0<I ∧ 0<J ∧ a=q*I+v*J ∧ b=p*I+u*J:=by
  let I:=u*a-v*b
  let J:=q*b-p*a
  have hI:I+v*b=u*a:=by dsimp only [I];omega
  have hJ:J+p*a=q*b:=by dsimp only [J];omega
  have aa:(q*I+v*J)+(q*v*b+p*v*a)=a+(q*v*b+p*v*a):=by
    calc
      _=q*(I+v*b)+v*(J+p*a):=by simp only [Nat.mul_add];ac_rfl
      _=q*(u*a)+v*(q*b):=by rw [hI,hJ]
      _=(u*q)*a+(q*v)*b:=by ac_rfl
      _=_:=by rw [det,Nat.add_mul,Nat.one_mul];ac_rfl
  have bb:(p*I+u*J)+(p*v*b+p*u*a)=b+(p*v*b+p*u*a):=by
    calc
      _=p*(I+v*b)+u*(J+p*a):=by simp only [Nat.mul_add];ac_rfl
      _=p*(u*a)+u*(q*b):=by rw [hI,hJ]
      _=(u*q)*b+(p*u)*a:=by ac_rfl
      _=_:=by rw [det,Nat.add_mul,Nat.one_mul];ac_rfl
  change 0<I ∧ 0<J ∧ a=q*I+v*J ∧ b=p*I+u*J
  exact ⟨by dsimp only [I];omega,by dsimp only [J];omega,by omega,by omega⟩

/-- Both halves of an order crossing consume strictly positive amounts
of both Farey coordinates. Thus the lag is confined to interior lattice
points of the whole row's coordinate rectangle. -/
theorem positive_split_coordinates {a b s t p q u v:Nat}
    (sa:s≤a)(tb:t≤b)(det:u*q=p*v+1)
    (l1:p*s<q*t)(r1:v*t<u*s)
    (l2:p*(a-s)<q*(b-t))(r2:v*(b-t)<u*(a-s)):
    ∃I J,0<I ∧ I<u*a-v*b ∧ 0<J ∧ J<q*b-p*a ∧ s=q*I+v*J ∧ t=p*I+u*J:=by
  let I:=u*s-v*t
  let J:=q*t-p*s
  have qx:=farey_positive_coordinates l1 r1 det
  have qy:=farey_positive_coordinates l2 r2 det
  have ua:u*a=u*s+u*(a-s):=by
    rw [←Nat.mul_add,Nat.add_sub_of_le sa]
  have vb:v*b=v*t+v*(b-t):=by
    rw [←Nat.mul_add,Nat.add_sub_of_le tb]
  have qb:q*b=q*t+q*(b-t):=by
    rw [←Nat.mul_add,Nat.add_sub_of_le tb]
  have pa:p*a=p*s+p*(a-s):=by
    rw [←Nat.mul_add,Nat.add_sub_of_le sa]
  refine ⟨I,J,qx.1,?_,qx.2.1,?_,qx.2.2.1,qx.2.2.2⟩
  · dsimp only [I];rw [ua,vb];omega
  · dsimp only [J];rw [qb,pa];omega

end CollatzLib.CycleShape.Packed
