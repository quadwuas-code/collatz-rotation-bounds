import CollatzLib.FiveRunIndex
namespace CollatzLib.CycleShape.FiveRuns
open Collatz ValuationDistance
/-- From a real cycle with a proper shift and exactly s unequal
valuations, rotate the pair and obtain all nondegenerate panels.
Each true minimum lies before its panel's terminal differing update.
The two supporting near-return bounds agree, regardless of shift. -/
theorem true_any_panel_list {a b m k s:Nat}(sp:0<s)(odd:m%2=1)(ret:hopIter a m=m)(time:hopTime a m=b)
    (first:∀ r, 0 < r → r < a → hopIter r m≠m)(kp:0<k)(ka:k<a)
    (five:oddHamming a m (hopIter k m)=s):
    ∃x y ps,Chain a x y ps ∧ ps.length=s ∧ y=hopIter k x ∧ (∀ r, 0 < r → r < a → hopIter r x≠x) ∧ hopIter a x=x ∧ hopIter a y=y ∧
      hopTime a x=b ∧ hopTime a y=b ∧ (∀j,hopIter j x≠hopIter j y) ∧
      (∃p rest,ps=p::rest ∧ ∃t,t<p.len ∧ hopIter t p.x=m) ∧
      (∃j,∃hj:j<ps.length,∃t,t<(ps[j]).len ∧ hopIter t (ps[j]).y=m):=by
  let z:=hopIter k m
  have oz:z%2=1:=(hop_bridge k m odd).2.2.1
  have rz:=rotated_return_time ret k
  have pos:0<oddHamming a m z:=by change 0<oddHamming a m (hopIter k m);omega
  obtain ⟨h,t,ht,ha,mx,en,num,clean⟩:=rotate_for_minimum ret rz.1 pos
  let x:=hopIter h m;let y:=hopIter h z
  obtain ⟨ps,chain,n⟩:=chain_exists a x y (hop_bridge h m odd).2.2.1 (hop_bridge h z oz).2.2.1 en
  have five':ps.length=s:=n.trans (num.trans five)
  have xx:=rotated_return_time ret h;have yy:=rotated_return_time rz.1 h
  have lag:y=hopIter k x:=by
    dsimp only [x,y,z];rw [←(hop_chain k h m).1,←(hop_chain h k m).1,Nat.add_comm k h]
  have primX:∀ r, 0 < r → r < a → hopIter r x≠x:=by
    intro r rp ra eq
    apply paired_distinct odd ret first rp ra h
    calc hopIter h (hopIter r m)=hopIter (r+h) m:=(hop_chain ..).1.symm
         _=hopIter (h+r) m:=by rw [Nat.add_comm]
         _=x:=by rw [(hop_chain ..).1];exact eq
  refine ⟨x,y,ps,chain,five',lag,primX,xx.1,yy.1,xx.2.trans time,yy.2.trans (rz.2.trans time),?_,?_,?_⟩
  · intro j;dsimp only [x,y];rw [←(hop_chain ..).1,←(hop_chain ..).1]
    exact (paired_distinct odd ret first kp ka (h+j)).symm
  · cases ps with
    | nil=>simp at five';omega
    | cons p rest=>
      have origin:=chain.boundary 0 (by simp)
      have vx:p.x=x:=origin.1;have vy:p.y=y:=origin.2.1
      refine ⟨p,rest,rfl,t,first_contains p vx vy clean,?_⟩;rw [vx];exact mx
  · let v:=(k+h)%a
    have ap:=kp.trans ka
    have va:v<a:=Nat.mod_lt _ ap
    have at0:hopIter v m=y:=by dsimp only [v,y,z];rw [odd_clock_wrap ret,(hop_chain ..).1]
    let u:=(a-v)%a
    have ua:u<a:=Nat.mod_lt _ ap
    have ym:hopIter u y=m:=by
      calc hopIter u y=hopIter (a-v) y:=odd_clock_wrap yy.1 _
           _=hopIter (a-v) (hopIter v m):=congrArg (hopIter (a-v)) at0.symm
           _=m:=by rw [←(hop_chain ..).1,Nat.add_sub_of_le va.le,ret]
    obtain ⟨j,hj,r,rl,dt⟩:=chain.locate u ua
    refine ⟨j,hj,r,rl,?_⟩
    have eq:= (chain.boundary j hj).2.1
    rw [eq,←(hop_chain ..).1,dt,ym]
end CollatzLib.CycleShape.FiveRuns
