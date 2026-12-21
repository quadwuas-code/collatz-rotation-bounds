import CollatzLib.AnyRunPrefix
import CollatzLib.FiveRunIdentity
namespace CollatzLib.CycleShape.FiveRuns
open Collatz RankRate Circuit
namespace Necklace
variable {s a b m:Nat}

/-- The same endpoint may serve as the common factor on both residual
terms, on either side. The remaining two entries are pure powers times the
two neighboring nonzero signed quotients. -/
theorem four_terms (c:Necklace s a b m)(j:Nat)(j5:j < s)(t:Nat)(t2:t ≤ 1):
    let p:=c.pane j
    let n:=c.pane ((j+1)%s)
    let u:ℤ:=start n t
    (3:ℤ)^p.len*p.q-2^(extra p (1-t)+n.fee)*n.q-2^p.dy*u+2^p.dx*u=0:=by
  let p:=c.pane j;let n:=c.pane ((j+1)%s)
  have link:p.X=n.x ∧ p.Y=n.y:=by dsimp only [n];rw [c.wrap];exact c.link j j5
  have g:=p.qspec.2
  rw [link.1,link.2] at g
  have nxy:=n.qspec.1
  change 3^p.len*p.q-2^(extra p (1-t)+n.fee)*n.q-2^p.dy*(start n t:ℤ)+2^p.dx*(start n t:ℤ)=0
  interval_cases t <;> simp only [Nat.sub_zero,Nat.sub_self,start,extra,ite_true,one_ne_zero,ite_false,pow_add] <;>
    rw [g]
  · linear_combination (2:ℤ)^p.dy*nxy
  · linear_combination (2:ℤ)^p.dx*nxy

theorem end_coprime (c:Necklace s a b m)(j:Nat)(j5:j < s)(t:Nat):
    (start (c.pane ((j+1)%s)) t).Coprime 6:=by
  rw [c.wrap];have lk:=c.link j j5
  by_cases eq:t=0
  · rw [start,if_pos eq,←lk.1];exact (c.pane j).Xcop
  · rw [start,if_neg eq,←lk.2];exact (c.pane j).Ycop


end Necklace
end CollatzLib.CycleShape.FiveRuns
