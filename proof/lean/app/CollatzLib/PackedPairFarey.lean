import CollatzLib.PackedPairPrice
import CollatzLib.PackedRawCycleClock
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
private theorem pow_swap_pair (x y z:Nat):(x^y)^z=(x^z)^y:=by rw [←Nat.pow_mul,Nat.mul_comm y z,Nat.pow_mul]

/-- Exact natural-number Farey test, with no logarithm or floating point. -/
theorem paired_farey_factors {B x G p q u v g A C:Nat}(xp:0<x)(bp:0<B)(ret:scalarIter B x=x)
    (min_:∀i<B,x≤scalarIter i x)(floor:G≤x)(mp:5≤x)
    (qp:0<q)(lo:2^p≤3^q)(hi:(9*G+5)^v<2^(2*u)*G^v)(det:u*q=p*v+1)
    (gp:0<g)(factorA:pCount B x=g*A)(factorB:B=g*C):q+v≤A:=by
  let a:=pCount B x
  obtain ⟨ap,gap⟩:=true_short_gap bp xp ret
  change 0<a at ap
  change 3^a<2^B at gap
  have raw:=pair_clock mp ret min_
  change 2^(2*B)*x^a≤(9*x+5)^a at raw
  have compare:(9*x+5)*G≤(9*G+5)*x:=by
    rw [Nat.add_mul,Nat.add_mul]
    have e:(9*x)*G=(9*G)*x:=by ac_rfl
    rw [e];exact Nat.add_le_add_left (Nat.mul_le_mul_left 5 floor) _
  have pmul:=Nat.pow_le_pow_left compare a
  rw [Nat.mul_pow,Nat.mul_pow] at pmul
  have up:2^(2*B)*G^a≤(9*G+5)^a:=by
    have w:=Nat.mul_le_mul_right (G^a) raw
    have e:(2^(2*B)*x^a)*G^a=(2^(2*B)*G^a)*x^a:=by ac_rfl
    rw [e] at w
    exact (Nat.mul_le_mul_right_iff (Nat.pow_pos xp)).mp (Nat.le_trans w pmul)
  have below:p*a<q*B:=by
    by_cases no:q*B≤p*a
    · have r:(3^q)^a<2^(q*B):=by
        rw [Nat.mul_comm q B,Nat.pow_mul,pow_swap_pair 3 q a]
        exact Nat.pow_lt_pow_left gap (by omega:q≠0)
      have s:2^(p*a)≤(3^q)^a:=by
        rw [Nat.pow_mul]
        exact Nat.pow_le_pow_left lo a
      have t:=Nat.pow_le_pow_right (by decide:0<2) no
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans t s)) r)
    · omega
  have above:v*B<u*a:=by
    by_cases no:u*a≤v*B
    · have s:=Nat.pow_le_pow_left up v
      have g:=Nat.pow_lt_pow_left hi (by omega:a≠0)
      rw [Nat.mul_pow,pow_swap_pair G a v,pow_swap_pair (9*G+5) a v] at s
      rw [Nat.mul_pow] at g
      have f:=Nat.lt_of_le_of_lt s g
      have z:(2^(2*B))^v<(2^(2*u))^a:=Nat.lt_of_mul_lt_mul_right f
      rw [←Nat.pow_mul,←Nat.pow_mul] at z
      have n: (2*u)*a≤(2*B)*v := by
        have e:=Nat.mul_le_mul_left 2 no
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using e
      exact False.elim ((Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide:0<2) n)) z)
    · omega
  have bl:p*A<q*C:=by
    change p*pCount B x<q*B at below
    rw [factorA,factorB] at below
    have h:g*(p*A)<g*(q*C):=by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using below
    exact (Nat.mul_lt_mul_left gp).mp h
  have ab:v*C<u*A:=by
    change v*B<u*pCount B x at above
    rw [factorA,factorB] at above
    have h:g*(v*C)<g*(u*A):=by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using above
    exact (Nat.mul_lt_mul_left gp).mp h
  have aa:=Nat.mul_le_mul_left v (Nat.succ_le_of_lt bl)
  have bb:=Nat.mul_le_mul_left q (Nat.succ_le_of_lt ab)
  have dd:=congrArg (fun j=>j*A) det
  have nn:v*(p*A+1)+q*(v*C+1)≤v*(q*C)+q*(u*A):=Nat.add_le_add aa bb
  let Z:=(p*v)*A+(q*v)*C
  have left:v*(p*A+1)+q*(v*C+1)=Z+(q+v):=by
    rw [Nat.mul_add v,Nat.mul_add q,Nat.mul_one,Nat.mul_one]
    dsimp only [Z];ac_rfl
  have right:v*(q*C)+q*(u*A)=Z+A:=by
    calc
      _=(q*v)*C+(u*q)*A:=by ac_rfl
      _=_:=by rw [dd,Nat.add_mul,Nat.one_mul];dsimp only [Z];ac_rfl
  rw [left,right] at nn
  omega
end CollatzLib.CycleShape.Packed
