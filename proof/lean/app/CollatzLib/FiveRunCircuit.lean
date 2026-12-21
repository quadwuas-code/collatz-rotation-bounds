import CollatzLib.FiveRunIndex
namespace CollatzLib.CycleShape.FiveRuns
open Collatz ValuationDistance

def getP (ps:List Panel)(sz:ps.length=5)(i:Nat):Panel:=
  ps[i%5]'(by rw [sz];exact Nat.mod_lt _ (by decide))
theorem getP_eq (ps:List Panel)(sz:ps.length=5){i:Nat}(i5:i<5):
    getP ps sz i=ps[i]'(by omega):=by simp [getP,Nat.mod_eq_of_lt i5]
theorem date_succ (ps:List Panel)(i:Nat)(il:i<ps.length):
    date ps (i+1)=date ps i+(ps[i]).len:=by
  induction ps generalizing i with
  | nil=>simp at il
  | cons p ps ih=>
    cases i with
    | zero=>simp [date]
    | succ i=>
      rw [date_drop,date_drop,ih i (by simpa using il)]
      simp only [List.getElem_cons_succ,Nat.add_assoc]

structure Circuit (a b m:Nat) where
  pane:Nat→Panel
  wrap:∀i,pane (i%5)=pane i
  link:∀i,i<5→(pane i).X=(pane (i+1)).x ∧ (pane i).Y=(pane (i+1)).y
  period:(∑i∈Finset.range 5,(pane i).len)=a
  xret:hopIter a (pane 0).x=(pane 0).x
  yret:hopIter a (pane 0).y=(pane 0).y
  xtime:hopTime a (pane 0).x=b
  ytime:hopTime a (pane 0).y=b
  sep:∀i,i<5→(pane i).x≠(pane i).y
  minX:∃t,t<(pane 0).len ∧ hopIter t (pane 0).x=m
  minY:∃j,j<5 ∧ ∃t,t<(pane j).len ∧ hopIter t (pane j).y=m

theorem true_circuit {a b m k:Nat}(odd:m%2=1)(ret:hopIter a m=m)(time:hopTime a m=b)
    (first:∀ r, 0 < r → r < a → hopIter r m≠m)(kp:0<k)(ka:k<a)
    (five:oddHamming a m (hopIter k m)=5):Nonempty (Circuit a b m):=by
  obtain ⟨x,y,ps,c,sz,xr,yr,xt,yt,se,mx,my⟩:=true_panel_list odd ret time first kp ka five
  let p:=getP ps sz
  have firstP: (p 0).x=x ∧ (p 0).y=y:=by
    dsimp only [p];rw [getP_eq ps sz (by decide:0<5)]
    have q:=c.boundary 0 (by omega)
    exact ⟨q.1,q.2.1⟩
  have pairAt (i:Nat)(i5:i<5):
      (p i).x=hopIter (date ps i) x ∧ (p i).y=hopIter (date ps i) y:=by
    dsimp only [p];rw [getP_eq ps sz i5];have q:=c.boundary i (by omega);exact ⟨q.1,q.2.1⟩
  have adds (i:Nat)(i5:i<5):date ps (i+1)=date ps i+(p i).len:=by
    dsimp only [p];rw [getP_eq ps sz i5];exact date_succ ps i (by omega)
  have sum (t:Nat)(t5:t≤5):∑i∈Finset.range t,(p i).len=date ps t:=by
    induction t with
    | zero=>simp [date]
    | succ t ih=>rw [Finset.sum_range_succ,ih (by omega),adds t (by omega)]
  have pb (i:Nat):p (i%5)=p i:=by dsimp only [p,getP];simp
  have z5:date ps 5=a:=by rw [←sz];exact c.all.1
  refine ⟨⟨p,pb,?_,(sum 5 le_rfl).trans z5,by rw [firstP.1,xr],by rw [firstP.2,yr],
    by rw [firstP.1,xt],by rw [firstP.2,yt],?_,?_,?_⟩⟩
  · intro i i5
    have pv: (p i).X=hopIter (date ps (i+1)) x ∧ (p i).Y=hopIter (date ps (i+1)) y:=by
      dsimp only [Panel.X,Panel.Y];rw [(pairAt i i5).1,(pairAt i i5).2,←(hop_chain ..).1,←(hop_chain ..).1,←adds i i5];exact ⟨rfl,rfl⟩
    by_cases more:i+1<5
    · exact ⟨pv.1.trans (pairAt _ more).1.symm,pv.2.trans (pairAt _ more).2.symm⟩
    · have eq:i+1=5:=by omega
      rw [eq,z5,xr,yr] at pv
      have f:p 5=p 0:=(pb 5).symm
      rw [eq,f,firstP.1,firstP.2];exact pv
  · intro i il;rw [(pairAt i il).1,(pairAt i il).2];exact se _
  · obtain ⟨p0,rest,eq,t,tl,hit⟩:=mx
    have v:p 0=p0:=by dsimp only [p];rw [getP_eq ps sz (by decide:0<5)];subst ps;rfl
    exact ⟨t,v ▸ tl,v ▸ hit⟩
  · obtain ⟨i,ih,t,tl,hit⟩:=my
    have j5:i<5:=by omega
    refine ⟨i,j5,t,?_,?_⟩ <;> dsimp only [p] <;> rw [getP_eq ps sz j5] <;> assumption
end CollatzLib.CycleShape.FiveRuns
