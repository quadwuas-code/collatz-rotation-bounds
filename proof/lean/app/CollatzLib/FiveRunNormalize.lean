import CollatzLib.FiveRunGcd
namespace CollatzLib.CycleShape.FiveRuns
/-- Height of the four integer terms; the two common-endpoint terms are
U and 2^k U, so the latter suffices in the maximum. -/
def tubeHeight (l f k g h u:Nat):Nat:=max (3^l*g) (max (2^f*h) (2^k*u))

theorem tube_scale (l f k d g h u:Nat):
    tubeHeight l f k (d*g) (d*h) (d*u)=d*tubeHeight l f k g h u:=by
  unfold tubeHeight
  rw [show 3^l*(d*g)=d*(3^l*g) by ring,show 2^f*(d*h)=d*(2^f*h) by ring,
    show 2^k*(d*u)=d*(2^k*u) by ring,max_scale,max_scale]

theorem tube_primitive {l f k g h u:Nat}(up:0 < u)(cop:u.Coprime 6):
    let d:=content g h u
    (((3^l*(g/d)).gcd (2^f*(h/d))).gcd (u/d)).gcd (2^k*(u/d))=1:=by
  obtain ⟨dp,dg,dh,du,one⟩:=primitive_base g h u up
  let d:=content g h u
  have eu:d*(u/d)=u:=Nat.mul_div_cancel' du
  have u0:0 < u/d:=by by_contra! no;rw [Nat.eq_zero_of_le_zero no,Nat.mul_zero] at eu;omega
  have ud:u/d∣u:=⟨d,by simpa only [Nat.mul_comm] using eu.symm⟩
  have cop0:(u/d).Coprime 6:=cop.of_dvd_left ud
  exact (prime_content u0 cop0).trans one

theorem tube_normalize {l f k g h u a:Nat}(gp:0 < g)(hp:0 < h)(up:0 < u)
    (cap:tubeHeight l f k g h u ≤ 2^(10*a))
    (sv:2^a*(g*h*u^2)^1000 < (tubeHeight l f k g h u)^1000):
    let d:=content g h u
    let v:=(g/d)*(h/d)*(u/d)^2
    let H:=tubeHeight l f k (g/d) (h/d) (u/d)
    2^a < H^1000 ∧ v^10000 < H^9999:=by
  let d:=content g h u
  obtain ⟨dp,dg,dh,du,_⟩:=primitive_base g h u up
  have eg:d*(g/d)=g:=Nat.mul_div_cancel' dg
  have eh:d*(h/d)=h:=Nat.mul_div_cancel' dh
  have eu:d*(u/d)=u:=Nat.mul_div_cancel' du
  have divp {x:Nat}(xp:0 < x)(eq:d*(x/d)=x):0 < x/d:=by
    by_contra! non;rw [Nat.eq_zero_of_le_zero non,Nat.mul_zero] at eq;omega
  have gp0:=divp gp eg;have hp0:=divp hp eh;have up0:=divp up eu
  let H:=tubeHeight l f k (g/d) (h/d) (u/d)
  let v:=(g/d)*(h/d)*(u/d)^2
  have vp:0 < v:=by dsimp only [v];positivity
  have Hpos:0 < H:=(Nat.mul_pos (Nat.pow_pos (by decide:0<3)) gp0).trans_le (le_max_left ..)
  have scale:d*H=tubeHeight l f k g h u:=by
    change d*tubeHeight l f k _ _ _=_
    rw [←tube_scale,eg,eh,eu]
  have va:d^4*v=g*h*u^2:=by
    calc d^4*v=(d*(g/d))*(d*(h/d))*(d*(u/d))^2:=by dsimp only [v];ring
         _=_:=by rw [eg,eh,eu]
  have scaled:2^a*(d^4*v)^1000 < (d*H)^1000:=by rw [va,scale];exact sv
  have Hcap:H ≤ 2^(10*a):=by
    calc H ≤ d*H:=by simpa using Nat.mul_le_mul_right H dp
         _=tubeHeight l f k g h u:=scale
         _ ≤ _:=cap
  exact effective_height_gap vp (saving_divide dp Hpos scaled) Hcap
end CollatzLib.CycleShape.FiveRuns
