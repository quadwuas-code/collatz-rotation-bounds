import CollatzLib.FiveRunCut
namespace CollatzLib.CycleShape.FiveRuns
open Collatz ValuationDistance
def date (ps:List Panel)(j:Nat):Nat:=((ps.take j).map Panel.len).sum
noncomputable def timeX (ps:List Panel)(j:Nat):Nat:=((ps.take j).map (fun p=>p.fee+p.dx)).sum
noncomputable def timeY (ps:List Panel)(j:Nat):Nat:=((ps.take j).map (fun p=>p.fee+p.dy)).sum

theorem date_drop (ps:List Panel)(p:Panel)(j:Nat):date (p::ps) (j+1)=p.len+date ps j:=by simp [date]
theorem countX_drop (ps:List Panel)(p:Panel)(j:Nat):timeX (p::ps) (j+1)=(p.fee+p.dx)+timeX ps j:=by simp [timeX]
theorem countY_drop (ps:List Panel)(p:Panel)(j:Nat):timeY (p::ps) (j+1)=(p.fee+p.dy)+timeY ps j:=by simp [timeY]

theorem Chain.boundary {a x y:Nat}{ps:List Panel}(c:Chain a x y ps)(j:Nat)(jl:j<ps.length):
    let p:=ps[j]
    p.x=hopIter (date ps j) x ∧ p.y=hopIter (date ps j) y ∧
    hopTime (date ps j) x=timeX ps j ∧ hopTime (date ps j) y=timeY ps j ∧ date ps j<a:=by
  induction c generalizing j with
  | nil x y=>simp at jl
  | @cons p n ps tail ih=>
    cases j with
    | zero=>change p.x=hopIter 0 p.x ∧ p.y=hopIter 0 p.y ∧ hopTime 0 p.x=0 ∧ hopTime 0 p.y=0 ∧ 0<p.len+n
            exact ⟨rfl,rfl,rfl,rfl,by dsimp only [Panel.len];omega⟩
    | succ j=>
      have jlt:j<ps.length:=by simpa using jl
      obtain ⟨hx,hy,tx,ty,small⟩:=ih j jlt
      change ps[j].x=hopIter _ p.x ∧ ps[j].y=hopIter _ p.y ∧ _ ∧ _ ∧ _
      rw [date_drop,countX_drop,countY_drop,(hop_chain ..).1,(hop_chain ..).1,(hop_chain ..).2,(hop_chain ..).2]
      exact ⟨hx,hy,by rw [p.clocks.1];exact congrArg (_+·) tx,by rw [p.clocks.2];exact congrArg (_+·) ty,by omega⟩

theorem Chain.all {a x y:Nat}{ps:List Panel}(c:Chain a x y ps):
    date ps ps.length=a ∧ hopTime a x=timeX ps ps.length ∧ hopTime a y=timeY ps ps.length:=by
  induction c with
  | nil=>exact ⟨rfl,rfl,rfl⟩
  | @cons p n ps tail ih=>
    simp only [List.length_cons,date_drop,countX_drop,countY_drop]
    obtain ⟨end_,hx,hy⟩:=ih
    rw [end_,(hop_chain ..).2,(hop_chain ..).2,p.clocks.1,p.clocks.2]
    exact ⟨rfl,congrArg (_+·) hx,congrArg (_+·) hy⟩

theorem Chain.locate {a x y:Nat}{ps:List Panel}(c:Chain a x y ps)(i:Nat)(il:i<a):
    ∃j,∃hj:j<ps.length,∃t,t<(ps[j]).len ∧ date ps j+t=i:=by
  induction c generalizing i with
  | nil=>omega
  | @cons p n ps rest ih=>
    by_cases small:i<p.len
    · exact ⟨0,by simp,i,small,by simp [date]⟩
    obtain ⟨j,hj,t,tl,dt⟩:=ih (i-p.len) (by omega)
    refine ⟨j+1,by simp [hj],t,tl,?_⟩
    rw [date_drop];omega

theorem paired_distinct {a x k:Nat}(odd:x%2=1)(ret:hopIter a x=x)
    (first:∀ r, 0 < r → r < a → hopIter r x≠x)(kp:0<k)(ka:k<a)(j:Nat):
    hopIter j (hopIter k x)≠hopIter j x:=by
  intro eq
  let u:=j%a;have ua:u<a:=Nat.mod_lt _ (kp.trans ka)
  have ry:hopIter a (hopIter k x)=hopIter k x:=(rotated_return_time ret k).1
  have shifted:hopIter u (hopIter k x)=hopIter u x:=by rw [odd_clock_wrap ry,odd_clock_wrap ret,eq]
  have after:=congrArg (hopIter (a-u)) shifted
  rw [←(hop_chain u (a-u) (hopIter k x)).1,←(hop_chain u (a-u) x).1,Nat.add_sub_of_le ua.le,ret,ry] at after
  exact first k kp ka after

/-- From a real cycle with a proper shift and exactly five unequal
valuations, rotate the pair and obtain all five nondegenerate panels.
Each true minimum lies before its panel's terminal differing update.
The two supporting near-return bounds agree, regardless of shift. -/
theorem true_panel_list {a b m k:Nat}(odd:m%2=1)(ret:hopIter a m=m)(time:hopTime a m=b)
    (first:∀ r, 0 < r → r < a → hopIter r m≠m)(kp:0<k)(ka:k<a)
    (five:oddHamming a m (hopIter k m)=5):
    ∃x y ps,Chain a x y ps ∧ ps.length=5 ∧ hopIter a x=x ∧ hopIter a y=y ∧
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
  have five':ps.length=5:=n.trans (num.trans five)
  have xx:=rotated_return_time ret h;have yy:=rotated_return_time rz.1 h
  refine ⟨x,y,ps,chain,five',xx.1,yy.1,xx.2.trans time,yy.2.trans (rz.2.trans time),?_,?_,?_⟩
  · intro j;dsimp only [x,y];rw [←(hop_chain ..).1,←(hop_chain ..).1]
    exact (paired_distinct odd ret first kp ka (h+j)).symm
  · cases ps with
    | nil=>simp at five'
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
