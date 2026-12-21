import CollatzLib.FiveRunCircuit
import CollatzLib.FiveRunSizes
namespace CollatzLib.CycleShape.FiveRuns
open Collatz RankRate
namespace Circuit
variable {a b m:Nat}
def steps (c:Circuit a b m)(j:Nat):Nat:=∑i∈Finset.range j,(c.pane i).len
noncomputable def ticks (c:Circuit a b m)(t j:Nat):Nat:=∑i∈Finset.range j,
  ((c.pane i).fee+(if t=0 then (c.pane i).dx else (c.pane i).dy))
noncomputable def start (p:Panel)(t:Nat):Nat:=if t=0 then p.x else p.y
noncomputable def extra (p:Panel)(t:Nat):Nat:=if t=0 then p.dx else p.dy
theorem start_odd (p:Panel)(t:Nat):start p t%2=1:=by
  by_cases h:t=0 <;> simp [start,h,p.ox,p.oy]
theorem extra_le (p:Panel)(t:Nat):extra p t≤p.dx+p.dy:=by
  by_cases h:t=0 <;> simp [extra,h]
theorem step_at (c:Circuit a b m)(i:Nat)(il:i<5)(t:Nat):
    hopIter (c.pane i).len (start (c.pane i) t)=start (c.pane (i+1)) t ∧
    hopTime (c.pane i).len (start (c.pane i) t)=(c.pane i).fee+extra (c.pane i) t:=by
  by_cases h:t=0 <;> simp only [start,extra,if_pos,if_neg,h,ite_true,ite_false,not_false_eq_true]
  · exact ⟨(c.link i il).1,(c.pane i).clocks.1⟩
  · exact ⟨(c.link i il).2,(c.pane i).clocks.2⟩
theorem boundary (c:Circuit a b m)(t j:Nat)(jl:j≤5):
    hopIter (c.steps j) (start (c.pane 0) t)=start (c.pane j) t ∧
    hopTime (c.steps j) (start (c.pane 0) t)=c.ticks t j:=by
  induction j with
  | zero=>simp [steps,ticks,hopIter,hopTime]
  | succ j ih=>
    have sm:j<5:=by omega
    have z:=ih sm.le;have nxt:=c.step_at j sm t
    have sl:c.steps (j+1)=c.steps j+(c.pane j).len:=Finset.sum_range_succ ..
    have tl:c.ticks t (j+1)=c.ticks t j+((c.pane j).fee+extra (c.pane j) t):=Finset.sum_range_succ ..
    rw [sl,tl,(hop_chain ..).1,(hop_chain ..).2,z.1,z.2,nxt.1,nxt.2]
    exact ⟨rfl,rfl⟩
theorem strip (c:Circuit a b m)(near:2^b≤2*3^a)(t j:Nat)(jl:j≤5):
    let proxy:=height (start (c.pane 0) t)+alpha*c.steps j-c.ticks t j
    proxy≤height (start (c.pane j) t) ∧ height (start (c.pane j) t)≤proxy+1:=by
  have small:c.steps j≤a:=by
    calc c.steps j≤c.steps 5:=Finset.sum_le_sum_of_subset (Finset.range_mono jl)
         _=a:=c.period
  have ret:hopIter a (start (c.pane 0) t)=start (c.pane 0) t:=by
    by_cases h:t=0 <;> simp [start,h,c.xret,c.yret]
  have ct:hopTime a (start (c.pane 0) t)=b:=by
    by_cases h:t=0 <;> simp [start,h,c.xtime,c.ytime]
  have nr:2^hopTime a (start (c.pane 0) t)≤2*3^a:=by rw [ct];exact near
  have r:=prefix_log_strip (start_odd _ t) ret nr small
  have st:=c.boundary t j jl
  dsimp only at r ⊢;rw [st.1,st.2] at r;exact r
end Circuit
end CollatzLib.CycleShape.FiveRuns
