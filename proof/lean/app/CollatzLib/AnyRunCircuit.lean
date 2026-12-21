import CollatzLib.FiveRunCircuit
import CollatzLib.AnyRunIndex
namespace CollatzLib.CycleShape.FiveRuns
open Collatz ValuationDistance
def getN {s:Nat}(ps:List Panel)(sz:ps.length=s)(sp:0 < s)(i:Nat):Panel:=
  ps[i%s]'(by rw [sz];exact Nat.mod_lt _ sp)
theorem getN_eq {s:Nat}(ps:List Panel)(sz:ps.length=s)(sp:0 < s){i:Nat}(i5:i < s):
    getN ps sz sp i=ps[i]'(by omega):=by simp [getN,Nat.mod_eq_of_lt i5]
structure Necklace (s a b m:Nat) where
  pane:Nat → Panel
  wrap:∀i,pane (i%s)=pane i
  link:∀i,i < s → (pane i).X=(pane (i+1)).x ∧ (pane i).Y=(pane (i+1)).y
  shift:Nat
  shift_pos:0 < shift
  shift_lt:shift < a
  y_is_shift:(pane 0).y=hopIter shift (pane 0).x
  primitiveX:∀ r, 0 < r  →  r < a  →  hopIter r (pane 0).x≠(pane 0).x
  period:(∑i∈Finset.range s,(pane i).len)=a
  xret:hopIter a (pane 0).x=(pane 0).x
  yret:hopIter a (pane 0).y=(pane 0).y
  xtime:hopTime a (pane 0).x=b
  ytime:hopTime a (pane 0).y=b
  sep:∀i,i < s → (pane i).x≠(pane i).y
  minX:∃t,t<(pane 0).len ∧ hopIter t (pane 0).x=m
  minY:∃j,j < s ∧ ∃t,t<(pane j).len ∧ hopIter t (pane j).y=m

theorem true_necklace {s a b m k:Nat}(sp:0 < s)(odd:m%2=1)(ret:hopIter a m=m)(time:hopTime a m=b)
    (first:∀ r, 0 < r  →  r < a  →  hopIter r m≠m)(kp:0 < k)(ka:k < a)
    (five:oddHamming a m (hopIter k m)=s):∃N:Necklace s a b m,N.shift=k:=by
  obtain ⟨x,y,ps,c,sz,yshift,px,xr,yr,xt,yt,se,mx,my⟩:=true_any_panel_list sp odd ret time first kp ka five
  let p:=getN ps sz sp
  have firstP: (p 0).x=x ∧ (p 0).y=y:=by
    dsimp only [p];rw [getN_eq ps sz sp sp]
    have q:=c.boundary 0 (by omega)
    exact ⟨q.1,q.2.1⟩
  have pairAt (i:Nat)(i5:i < s):
      (p i).x=hopIter (date ps i) x ∧ (p i).y=hopIter (date ps i) y:=by
    dsimp only [p];rw [getN_eq ps sz sp i5];have q:=c.boundary i (by omega);exact ⟨q.1,q.2.1⟩
  have adds (i:Nat)(i5:i < s):date ps (i+1)=date ps i+(p i).len:=by
    dsimp only [p];rw [getN_eq ps sz sp i5];exact date_succ ps i (by omega)
  have sum (t:Nat)(t5:t ≤ s):∑i∈Finset.range t,(p i).len=date ps t:=by
    induction t with
    | zero=>simp [date]
    | succ t ih=>rw [Finset.sum_range_succ,ih (by omega),adds t (by omega)]
  have pb (i:Nat):p (i%s)=p i:=by dsimp only [p,getN];simp
  have z5:date ps s=a:=by rw [←sz];exact c.all.1
  refine ⟨⟨p,pb,?_,k,kp,ka,by rw [firstP.1,firstP.2,yshift],by rw [firstP.1];exact px,(sum s le_rfl).trans z5,by rw [firstP.1,xr],by rw [firstP.2,yr],
    by rw [firstP.1,xt],by rw [firstP.2,yt],?_,?_,?_⟩,rfl⟩
  · intro i i5
    have pv: (p i).X=hopIter (date ps (i+1)) x ∧ (p i).Y=hopIter (date ps (i+1)) y:=by
      dsimp only [Panel.X,Panel.Y];rw [(pairAt i i5).1,(pairAt i i5).2,←(hop_chain ..).1,←(hop_chain ..).1,←adds i i5];exact ⟨rfl,rfl⟩
    by_cases more:i+1 < s
    · exact ⟨pv.1.trans (pairAt _ more).1.symm,pv.2.trans (pairAt _ more).2.symm⟩
    · have eq:i+1=s:=by omega
      rw [eq,z5,xr,yr] at pv
      have f:p s=p 0:=by simpa using (pb s).symm
      rw [eq,f,firstP.1,firstP.2];exact pv
  · intro i il;rw [(pairAt i il).1,(pairAt i il).2];exact se _
  · obtain ⟨p0,rest,eq,t,tl,hit⟩:=mx
    have v:p 0=p0:=by dsimp only [p];rw [getN_eq ps sz sp sp];subst ps;rfl
    exact ⟨t,v ▸ tl,v ▸ hit⟩
  · obtain ⟨i,ih,t,tl,hit⟩:=my
    have j5:i < s:=by omega
    refine ⟨i,j5,t,?_,?_⟩ <;> dsimp only [p] <;> rw [getN_eq ps sz sp j5] <;> assumption
end CollatzLib.CycleShape.FiveRuns
