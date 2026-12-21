import CollatzLib.DescentConflict
import CollatzLib.ShortcutOddSet
namespace CollatzLib.CycleShape.OddRoof
open Collatz ValuationDistance RankCost

/-- Distinct n-bit factors wholly contained in the first T shortcut bits. -/
def prefixFactors (T n x:Nat):Finset (List Nat):=
  if n≤T then actualFactors (T-n+1) n x else ∅

theorem prefix_factors_subset {x b:Nat}(bp:0<b)(ret:shortIter b x=x)(i T n:Nat):
    prefixFactors T n (shortIter i x) ⊆ actualFactors b n x:=by
  intro v hv;dsimp only [prefixFactors] at hv
  split_ifs at hv with h
  · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨(i+j)%b,Finset.mem_range.mpr (Nat.mod_lt _ bp),?_⟩
    rw [short_wrapped ret,(short_add i j x).1]
  · exact False.elim (Finset.notMem_empty _ hv)

def orderCap (S K T:Nat):Nat:=2*S*(K+1)+1 + (2*S*((K+1)*(T+1)+1)+1)

private theorem room_of_order {S K T M b:Nat}(mb:M≤b)(mp:0<M)(large:orderCap S K T<M):
    2*S*((K+1)*(b/M+1+T)+1)+b/M+1<b:=by
  let C:=2*S*(K+1)+1;let D:=2*S*((K+1)*(T+1)+1)+1
  have pos:1≤b/M:=(Nat.le_div_iff_mul_le mp).mpr (by simpa using mb)
  have stretch:D≤D*(b/M):=Nat.le_mul_of_pos_right _ pos
  calc
    2*S*((K+1)*(b/M+1+T)+1)+b/M+1=C*(b/M)+D:=by dsimp [C,D];ring
    _ ≤ (C+D)*(b/M):=by rw [Nat.add_mul C D (b/M)];exact Nat.add_le_add_left stretch _
    _ < M*(b/M):=Nat.mul_lt_mul_of_pos_right large pos
    _ ≤ b:=Nat.mul_div_le b M

/-- For any triple of numeric parameters, high odd-shift order has a real
cycle phase contradicting the assertions of a finite low-complexity descent
criterion at those parameters. No external theorem used in this witness. -/
theorem high_order_local_witness {A:Nat}(w:RowReturn A)(odd:w.n%2=1)(minimum:∀j,w.n ≤ iterate j w.n)
    {k S K T:Nat}(kp:0<k)(ka:k<A*w.g)
    (few:oddHamming (A*w.g) w.n (hopIter k w.n)≤S)
    (large:orderCap S K T<(A*w.g)/(A*w.g).gcd k):
    ∃i,let y:=shortIter i w.n;let n:=y.log2
      2^T ≤ y ∧ (∀j,j≤K*n→y≤(shortIter j y)^2) ∧
      (prefixFactors (K*n) n y).card≤(2*S+1)*n:=by
  let a:=A*w.g;let b:=w.B*w.g;let M:=a/(a.gcd k);let u:=b/M+1+T
  have clk:ClockFacts a b w.n:=(full_facts w odd minimum).1
  have ap:0<a:=by change 0<A*w.g;omega
  have mp:0<M:=by
    change 0<a/(a.gcd k)
    exact Nat.div_pos (Nat.le_of_dvd ap (Nat.gcd_dvd_left ..)) (Nat.gcd_pos_of_pos_left k ap)
  have mb:M≤b:=(Nat.div_le_self ..).trans clk.below.le
  have room:=room_of_order mb mp large
  obtain ⟨i,high,span,cap⟩:=witness_against_constants w odd minimum kp ka
      (show 0<u from (Nat.succ_pos (b/M)).trans_le (Nat.le_add_right _ _)) few (show b/M+1≤u from Nat.le_add_right _ _) room
  let y:=shortIter i w.n
  have lower:2^T≤2^u:=Nat.pow_le_pow_right (by decide:0<2) (show T≤u from Nat.le_add_left _ _)
  exact ⟨i,lower.trans high,span,(Finset.card_le_card (prefix_factors_subset
      (ap.trans clk.below) clk.closed i (K*y.log2) y.log2)).trans cap⟩

/-- Isolates the *unformalized* input, without declaring it as an axiom.
Take K,T from an external finite-descent theorem for coefficient 2S+1. -/
theorem order_bound_of_finite_descent {A:Nat}(w:RowReturn A)(odd:w.n%2=1)(minimum:∀j,w.n ≤ iterate j w.n)
    {k S K T:Nat}(kp:0<k)(ka:k<A*w.g)(few:oddHamming (A*w.g) w.n (hopIter k w.n)≤S)
    (descent:∀y:Nat,2^T ≤ y→(∀j,j≤K*y.log2→y≤(shortIter j y)^2)→
      (2*S+1)*y.log2<(prefixFactors (K*y.log2) y.log2 y).card):
    (A*w.g)/(A*w.g).gcd k≤orderCap S K T:=by
  by_contra! large
  obtain ⟨i,yh,stable,small⟩:=high_order_local_witness w odd minimum kp ka few large
  exact (Nat.not_lt_of_ge small) (descent _ yh stable)
end CollatzLib.CycleShape.OddRoof
