import CollatzLib.FiveRunGrowth
namespace CollatzLib.CycleShape.FiveRuns
open Collatz
namespace Circuit
variable {a b m:Nat}
theorem quotient_bound (c:Circuit a b m)(mp:0 < m)(cap:m ≤ 2^a)(j:Nat)(j5:j < 5):
    (c.pane j).q.natAbs ≤ 2^(3*a):=by
  let p:=c.pane j
  have x:p.x ≤ 2^(3*a):=c.upper_start mp cap 0 j (by decide) j5
  have y:p.y ≤ 2^(3*a):=c.upper_start mp cap 1 j (by decide) j5
  have d:=p.max_gap (c.sep _ j5)
  calc p.q.natAbs ≤ 2^p.fee*p.q.natAbs:=by simpa using Nat.mul_le_mul_right p.q.natAbs (show 1 ≤ 2^p.fee from Nat.two_pow_pos _)
       _ ≤ max p.x p.y:=d
       _ ≤ _:=max_le x y

theorem raw_height_bound (c:Circuit a b m)(mp:0 < m)(cap:m ≤ 2^a)(bc:b ≤ 2*a)
    (j:Nat)(j5:j < 5)(t:Nat)(t2:t ≤ 1):
    let p:=c.pane j
    let n:=c.pane ((j+1)%5)
    let u:=start n t
    max (3^p.len*p.q.natAbs) (max (2^(extra p (1-t)+n.fee)*n.q.natAbs) (2^(p.dx+p.dy)*u)) ≤ 2^(10*a):=by
  let p:=c.pane j;let k:=(j+1)%5;let n:=c.pane k;let u:=start n t
  have k5:k < 5:=Nat.mod_lt _ (by decide)
  have xu:u ≤ 2^(3*a):=c.upper_start mp cap t k t2 k5
  have gp:p.q.natAbs ≤ 2^(3*a):=c.quotient_bound mp cap j j5
  have gn:n.q.natAbs ≤ 2^(3*a):=c.quotient_bound mp cap k k5
  have pl:p.len ≤ a:=by have z:=c.len_within j j5;dsimp only [p];omega
  have qx:=c.fee_extra j 0 j5;have qy:=c.fee_extra j 1 j5
  have qc:=c.fee_extra j (1-t) j5;have nf:=c.fee_extra k 0 k5
  have pxy:p.dx+p.dy ≤ b:=by
    change p.fee+p.dx ≤ b at qx;change p.fee+p.dy ≤ b at qy
    rcases p.extras with ⟨x,y⟩|⟨x,y⟩ <;> omega
  have sn:extra p (1-t)+n.fee ≤ 4*a:=by
    change p.fee+extra p (1-t) ≤ b at qc
    change n.fee+n.dx ≤ b at nf;omega
  have mulCap {f e z:Nat}(wl:f ≤ 2^e)(ev:e ≤ 7*a)(ub:z ≤ 2^(3*a)):f*z ≤ 2^(10*a):=by
    exact (Nat.mul_le_mul wl ub).trans (by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega))
  change max (3^p.len*p.q.natAbs) (max (2^(extra p (1-t)+n.fee)*n.q.natAbs) (2^(p.dx+p.dy)*u)) ≤ _
  apply max_le
  · apply mulCap (e:=2*p.len) _ (by omega) gp
    calc 3^p.len ≤ 4^p.len:=Nat.pow_le_pow_left (by decide) _
         _=2^(2*p.len):=by rw [pow_mul];rfl
  · exact max_le (mulCap le_rfl (by omega) gn) (mulCap le_rfl (by omega) xu)
end Circuit
end CollatzLib.CycleShape.FiveRuns
