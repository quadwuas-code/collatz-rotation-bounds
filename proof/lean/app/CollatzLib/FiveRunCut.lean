import CollatzLib.FiveRunPanel
namespace CollatzLib.CycleShape.FiveRuns
open Collatz TurnSpread ValuationDistance
inductive Chain : Nat→Nat→Nat→List Panel→Prop
| nil (x y:Nat):Chain 0 x y []
| cons (p:Panel){n:Nat}{ps:List Panel}(tail:Chain n p.X p.Y ps):
    Chain (p.len+n) p.x p.y (p::ps)

/-- A circular cut after a mismatch gives a *complete* list of true
runs. There are exactly as many runs as unequal odd valuations. -/
theorem chain_exists (n x y:Nat)(ox:x%2=1)(oy:y%2=1)(en:EndsMismatch n x y):
    ∃ps,Chain n x y ps ∧ ps.length=oddHamming n x y:=by
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih=>
    by_cases z:n=0
    · subst n;exact ⟨[],.nil x y,rfl⟩
    let t:=leadOdd n x y
    obtain ⟨le,word,more⟩:=odd_lead_facts n x y
    have tl:t<n:=by
      by_contra! big
      have eq:leadOdd n x y=n:=by change t≤n at le;omega
      exact z (zero_of_full en eq)
    let p:Panel:=⟨x,y,t,ox,oy,word,first_diff tl⟩
    let r:=n-p.len
    have plen:p.len=t+1:=rfl
    have lt:r<n:=by dsimp only [r];omega
    have full:p.len+r=n:=by dsimp only [r];omega
    have er:EndsMismatch r p.X p.Y:=by
      intro j last
      have q:=en (p.len+j) (by omega)
      dsimp only [Panel.X,Panel.Y];rw [←(hop_chain ..).1,←(hop_chain ..).1];exact q
    obtain ⟨ps,chain,size⟩:=ih r lt p.X p.Y
      (hop_bridge p.len x ox).2.2.1 (hop_bridge p.len y oy).2.2.1 er
    refine ⟨p::ps,?_,?_⟩
    · rw [←full];exact .cons p chain
    · have eq:=more tl
      change oddHamming n x y=1+oddHamming r p.X p.Y at eq
      simp only [List.length_cons,size];omega

theorem first_contains (p:Panel){x y t:Nat}(vx:p.x=x)(vy:p.y=y)
    (clean:∀j,j<t→hopExp (hopIter j x)=hopExp (hopIter j y)):t<p.len:=by
  by_contra! before
  have cmp:=clean p.pre (by change p.pre+1≤t at before;omega)
  rw [←vx,←vy] at cmp;exact p.last cmp

private theorem every_equal {n x y:Nat}(sames:∀j,j<n→hopExp (hopIter j x)=hopExp (hopIter j y)):
    oddHamming n x y=0:=by
  induction n generalizing x y with
  | zero=>rfl
  | succ n ih=>
    have eq:=sames 0 (by omega);change hopExp x=hopExp y at eq
    rw [oddHamming,if_pos eq]
    simpa only [Nat.zero_add] using ih (x:=hop x) (y:=hop y) (fun j hj=>sames (j+1) (by omega))

/-- Rotate just past the *last* mismatch before the true minimum x.
Then the first run in the new pair contains x, and the final step of
the recorded period is known to be a genuine mismatch. -/
theorem rotate_for_minimum {a x y:Nat}(back:hopIter a x=x)(other:hopIter a y=y)(pos:0<oddHamming a x y):
    ∃h t,h+t=a ∧ h≤a ∧
    hopIter t (hopIter h x)=x ∧
    EndsMismatch a (hopIter h x) (hopIter h y) ∧
    oddHamming a (hopIter h x) (hopIter h y)=oddHamming a x y ∧
    ∀j,j<t→hopExp (hopIter j (hopIter h x))=hopExp (hopIter j (hopIter h y)):=by
  let S:=(Finset.range a).filter (fun j=>hopExp (hopIter j x)≠hopExp (hopIter j y))
  have non:S.Nonempty:=by
    by_contra none
    have ok:∀j,j<a→hopExp (hopIter j x)=hopExp (hopIter j y):=by
      intro j ja;by_contra neq;exact none ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ja,neq⟩⟩
    have z:=every_equal ok;omega
  let r:=S.max' non;let h:=r+1;let t:=a-h
  have m:=Finset.mem_filter.mp (Finset.max'_mem S non)
  have ra:r<a:=Finset.mem_range.mp m.1
  have ha:h≤a:=ra
  have ht:h+t=a:=Nat.add_sub_of_le ha
  have tx:hopIter t (hopIter h x)=x:=by rw [←(hop_chain ..).1,ht,back]
  have ty:hopIter t (hopIter h y)=y:=by rw [←(hop_chain ..).1,ht,other]
  have split:=ham_append h t x y;rw [ht] at split
  have again:=ham_append t h (hopIter h x) (hopIter h y);rw [Nat.add_comm t h,ht,tx,ty] at again
  refine ⟨h,t,ht,ha,tx,?_,by omega,?_⟩
  · intro j last
    rw [←(hop_chain ..).1,←(hop_chain ..).1,show h+j=a+r by dsimp only [h];omega,
      (hop_chain a r x).1,(hop_chain a r y).1,back,other]
    exact m.2
  · intro j jt;rw [←(hop_chain ..).1,←(hop_chain ..).1]
    by_contra d
    have hit:h+j∈S:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),d⟩
    have le:h+j≤r:=Finset.le_max' S _ hit;dsimp only [h] at le;omega
end CollatzLib.CycleShape.FiveRuns
