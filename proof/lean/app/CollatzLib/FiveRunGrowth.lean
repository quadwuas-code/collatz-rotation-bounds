import CollatzLib.FiveRunPrefix
namespace CollatzLib.CycleShape.FiveRuns
open Collatz

theorem hop_up (x:Nat)(odd:x%2=1):hop x ≤ 2*x:=by
  have pos:0 < x:=by omega
  have e:=hopExp_pos odd
  have two:2 ≤ 2^hopExp x:=by calc 2=2^1:=by decide
                                  _ ≤ _:=Nat.pow_le_pow_right (by decide) e
  have bound:=Nat.mul_le_mul_right (hop x) two;rw [←(hop_factor x).1] at bound;omega
theorem hops_up (x i:Nat)(odd:x%2=1):hopIter i x ≤ 2^i*x:=by
  induction i with
  | zero=>simp [hopIter]
  | succ i ih=>
    have h:=hop_up (hopIter i x) (hop_bridge i x odd).2.2.1
    calc hopIter (i+1) x=hop (hopIter i x):=(hop_chain i 1 x).1
         _ ≤ 2*hopIter i x:=h
         _ ≤ 2*(2^i*x):=Nat.mul_le_mul_left 2 ih
         _=2^(i+1)*x:=by rw [pow_succ];ring

namespace Circuit
variable {a b m:Nat}
theorem prefix_len_le (c:Circuit a b m)(j:Nat)(jl:j ≤ 5):c.steps j ≤ a:=
  (show c.steps j ≤ c.steps 5 from Finset.sum_le_sum_of_subset (Finset.range_mono jl)).trans_eq c.period
theorem len_within (c:Circuit a b m)(j:Nat)(jl:j < 5):c.steps j+(c.pane j).len ≤ a:=by
  have h:=c.prefix_len_le (j+1) (by omega);rwa [steps,Finset.sum_range_succ] at h

theorem time_budget (c:Circuit a b m)(t:Nat):c.ticks t 5=b:=by
  have h:=(c.boundary t 5 le_rfl).2
  have p:c.steps 5=a:=c.period
  rw [p] at h
  by_cases eq:t=0
  · rw [start,if_pos eq,c.xtime] at h;exact h.symm
  · rw [start,if_neg eq,c.ytime] at h;exact h.symm

theorem fee_extra (c:Circuit a b m)(j t:Nat)(j5:j < 5):
    (c.pane j).fee+extra (c.pane j) t ≤ b:=by
  have bound:((c.pane j).fee+extra (c.pane j) t) ≤ c.ticks t 5:=by
    apply Finset.single_le_sum (f:=fun i=>(c.pane i).fee+extra (c.pane i) t) (fun i _=>Nat.zero_le _) (Finset.mem_range.mpr j5)
  exact bound.trans_eq (c.time_budget t)

theorem upper_start (c:Circuit a b m)(mp:0 < m)(cap:m ≤ 2^a)(t j:Nat)(t2:t ≤ 1)(j5:j < 5):
    start (c.pane j) t ≤ 2^(3*a):=by
  have hit:∃s,s < 5 ∧ ∃r,r < (c.pane s).len ∧ hopIter r (start (c.pane s) t)=m:=by
    interval_cases t
    · exact ⟨0,by decide,c.minX⟩
    · exact c.minY
  obtain ⟨s,s5,r,rl,eq⟩:=hit
  let h:=c.steps s+r
  have hh:h ≤ a:=by have z:=c.len_within s s5;dsimp only [h];omega
  have ir:hopIter h (start (c.pane 0) t)=m:=by
    dsimp only [h];rw [(hop_chain ..).1,(c.boundary t s s5.le).1,eq]
  have ret:hopIter a (start (c.pane 0) t)=start (c.pane 0) t:=by
    by_cases eq:t=0 <;> simp [start,eq,c.xret,c.yret]
  have back:hopIter (a-h) m=start (c.pane 0) t:=by
    calc _=hopIter (a-h) (hopIter h (start (c.pane 0) t)):=congrArg _ ir.symm
         _=hopIter (h+(a-h)) (start (c.pane 0) t):=(hop_chain ..).1.symm
         _=_:=by rw [Nat.add_sub_of_le hh,ret]
  have mOdd:m%2=1:=ir ▸ (hop_bridge h (start (c.pane 0) t) (start_odd _ _)).2.2.1
  have jcap:=c.prefix_len_le j j5.le
  have ej:hopIter (a-h+c.steps j) m=start (c.pane j) t:=by
    rw [(hop_chain ..).1,back,(c.boundary t j j5.le).1]
  calc _=hopIter (a-h+c.steps j) m:=ej.symm
       _ ≤ 2^(a-h+c.steps j)*m:=hops_up _ _ mOdd
       _ ≤ 2^(2*a)*2^a:=Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) cap
       _=2^(3*a):=by rw [←pow_add];congr 1;omega

end Circuit
end CollatzLib.CycleShape.FiveRuns
