import CollatzLib.AnyRunLocal
import CollatzLib.LagPhysicalClock
import CollatzLib.FiveRunGrowth
namespace CollatzLib.CycleShape.FiveRuns.Necklace
open Collatz Circuit
variable {s a b m:Nat}
theorem prefix_cap (c:Necklace s a b m){j:Nat}(jl:j ≤ s):c.steps j ≤ a:=
  (show c.steps j ≤ c.steps s from Finset.sum_le_sum_of_subset (Finset.range_mono jl)).trans_eq c.period
theorem end_cap (c:Necklace s a b m){j:Nat}(jl:j < s):c.steps j+(c.pane j).len ≤ a:=by
  have h:=c.prefix_cap (j:=j+1) (by omega);rwa [steps,Finset.sum_range_succ] at h

/-- Only one turn of growth is charged, not two possibly overlapping
arcs from a chosen starting boundary. Valid for any number of cuts. -/
theorem upper2a (c:Necklace s a b m)(mc:m ≤ 2^a){j t:Nat}(jl:j < s)(tl:t ≤ 1):
    start (c.pane j) t ≤ 2^(2*a):=by
  have sp:0 < s:=by omega
  obtain ⟨v,vl,r,rl,atM⟩ : ∃v,v < s ∧ ∃r,r < (c.pane v).len ∧ hopIter r (start (c.pane v) t)=m:=by
    interval_cases t
    · exact ⟨0,sp,c.minX⟩
    · exact c.minY
  let h:=c.steps v+r;let z:=start (c.pane 0) t
  have hh:h < a:=by have u:=c.end_cap vl;dsimp only [h];omega
  have jh:c.steps j < a:=by have u:=c.end_cap jl;have hl:0 < (c.pane j).len:=Nat.succ_pos _;omega
  have hit:hopIter h z=m:=by dsimp only [h,z];rw [(hop_chain ..).1,(c.boundary t v vl.le).1,atM]
  have zr:hopIter a z=z:=by dsimp only [z];by_cases e:t=0 <;> simp [start,e,c.xret,c.yret]
  obtain ⟨le,vv⟩:=arc_reaches zr hh jh;rw [hit,(c.boundary t j jl.le).1] at vv
  have mo:m%2=1:=hit ▸ (hop_bridge h z (start_odd _ _)).2.2.1
  calc start (c.pane j) t=hopIter (arc a h (c.steps j)) m:=vv.symm
       _ ≤ 2^(arc a h (c.steps j))*m:=hops_up _ _ mo
       _ ≤ 2^a*2^a:=Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le) mc
       _=2^(2*a):=by rw [←pow_add];congr 1;omega

theorem upper_gap (c:Necklace s a b m)(mc:m ≤ 2^a){j:Nat}(jl:j < s):
    (c.pane j).q.natAbs ≤ 2^(2*a):=by
  let p:=c.pane j
  have xx:p.x ≤ 2^(2*a):=c.upper2a mc jl (t:=0) (by decide)
  have yy:p.y ≤ 2^(2*a):=c.upper2a mc jl (t:=1) (by decide)
  calc p.q.natAbs ≤ 2^p.fee*p.q.natAbs:=by simpa using Nat.mul_le_mul_right p.q.natAbs (Nat.two_pow_pos p.fee)
       _ ≤ max p.x p.y:=p.max_gap (c.sep j jl)
       _ ≤ _:=max_le xx yy

theorem fee_cap (c:Necklace s a b m){j:Nat}(jl:j < s)(t:Nat):
    (c.pane j).fee+extra (c.pane j) t ≤ b:=by
  have pt:= (c.boundary t s le_rfl).2
  have len:c.steps s=a:=c.period
  rw [len] at pt
  have ts:c.ticks t s=b:=by
    by_cases eq:t=0
    · rw [start,if_pos eq,c.xtime] at pt;exact pt.symm
    · rw [start,if_neg eq,c.ytime] at pt;exact pt.symm
  apply LE.le.trans_eq _ ts
  exact Finset.single_le_sum (f:=fun i=>(c.pane i).fee+extra (c.pane i) t)
    (fun i _=>Nat.zero_le _) (Finset.mem_range.mpr jl)

theorem jump_cap (c:Necklace s a b m){j:Nat}(jl:j < s):
    (c.pane j).dx+(c.pane j).dy ≤ b:=by
  have x:=c.fee_cap jl 0;have y:=c.fee_cap jl 1
  change (c.pane j).fee+(c.pane j).dx ≤ b at x
  change (c.pane j).fee+(c.pane j).dy ≤ b at y
  rcases (c.pane j).extras with ⟨z,_⟩|⟨_,z⟩ <;> omega
end CollatzLib.CycleShape.FiveRuns.Necklace
