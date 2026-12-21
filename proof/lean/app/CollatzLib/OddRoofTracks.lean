import CollatzLib.GiantValuation
namespace CollatzLib.CycleShape.OddRoof
abbrev Point:=Nat×Nat

def Good (a:Nat)(e:Nat→Nat)(p:Point):Prop:=p.1<a ∧ p.2<e p.1
def siteSet (a:Nat)(e:Nat→Nat):Finset Point:=(Finset.range a).biUnion (fun i=>(Finset.range (e i)).image (fun t=>(i,t)))

@[simp] theorem mem_site {a:Nat}{e:Nat→Nat}{p:Point}:p∈siteSet a e ↔ Good a e p:=by
  rcases p with ⟨i,t⟩;simp [siteSet,Good]

def step (a:Nat)(e:Nat→Nat)(p:Point):Point:=
  if p.2+1<e p.1 then (p.1,p.2+1) else ((p.1+1)%a,0)
def walk (a:Nat)(e:Nat→Nat):Nat→Point→Point
  | 0,p=>p
  | n+1,p=>walk a e n (step a e p)
def roofWord (a:Nat)(e:Nat→Nat):Nat→Point→List Nat
  | 0,_=>[]
  | n+1,p=>(if p.2=0 then 1 else 0)::roofWord a e n (step a e p)

theorem step_good {a:Nat}{e:Nat→Nat}{p:Point}(ap:0<a)(ep:∀i,0<e i)(good:Good a e p):Good a e (step a e p):=by
  dsimp only [Good,step];split_ifs with h
  · exact ⟨good.1,h⟩
  · exact ⟨Nat.mod_lt _ ap,ep _⟩

theorem walk_good {a:Nat}{e:Nat→Nat}(ap:0<a)(ep:∀i,0<e i)(n:Nat){p:Point}(good:Good a e p):Good a e (walk a e n p):=by
  induction n generalizing p with
  | zero=>exact good
  | succ n ih=>exact ih (step_good ap ep good)

def bad (a k:Nat)(e:Nat→Nat):Finset Nat:=(Finset.range a).filter (fun i=>e i≠e ((i+k)%a))
def anchors (a k:Nat)(e:Nat→Nat):Finset Point:=(bad a k e).biUnion (fun i=>{(i,0),(i,e i-1)})

theorem card_anchors (a k:Nat)(e:Nat→Nat):(anchors a k e).card≤2*(bad a k e).card:=by
  calc
    _ ≤ ∑ i∈bad a k e, ({(i,0),(i,e i-1)}:Finset Point).card:=Finset.card_biUnion_le
    _ ≤ ∑ _∈bad a k e, 2:=Finset.sum_le_sum (fun i _=>by simpa using Finset.card_insert_le (i,0) ({(i,e i-1)}:Finset Point))
    _ = _:=by simp [Nat.mul_comm]

def avoids (a k:Nat)(e:Nat→Nat)(n:Nat)(p:Point):Prop:=∀j,j<n→walk a e j p∉anchors a k e
def liftK (a k:Nat)(p:Point):Point:=((p.1+k)%a,p.2)

private theorem avoid_step {a k n:Nat}{e:Nat→Nat}{p:Point}(v:avoids a k e (n+1) p):
    avoids a k e n (step a e p):=fun j h=>v (j+1) (by omega)

private theorem lift_comm {a k:Nat}{e:Nat→Nat}{p:Point}(good:e p.1=e ((p.1+k)%a)):
    step a e (liftK a k p)=liftK a k (step a e p):=by
  dsimp only [liftK,step]
  by_cases small:p.2+1<e p.1
  · rw [if_pos small,if_pos (good ▸ small)]
  · rw [if_neg small,if_neg (good ▸ small),Nat.mod_add_mod,Nat.mod_add_mod];congr 2;omega

theorem zero_or_transport {a k n:Nat}{e:Nat→Nat}{p:Point}(ap:0<a)(ep:∀i,0<e i)
    (pg:Good a e p)(v:avoids a k e n p):
    roofWord a e n p=List.replicate n 0 ∨
      (Good a e (liftK a k p) ∧ roofWord a e n p=roofWord a e n (liftK a k p)):=by
  have transfer (N:Nat)(p:Point)(pg:Good a e p)(safe:e p.1=e ((p.1+k)%a) ∨ p.2=0)(v:avoids a k e N p):
      roofWord a e N p=roofWord a e N (liftK a k p):=by
    induction N generalizing p with
    | zero=>rfl
    | succ n ih=>
      have eq:e p.1=e ((p.1+k)%a):=by
        rcases safe with good|bottom
        · exact good
        · by_contra b
          have z:=v 0 (by omega)
          apply z
          exact Finset.mem_biUnion.mpr ⟨p.1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr pg.1,b⟩,by cases p;simp_all [walk]⟩
      have nxt:e (step a e p).1=e (((step a e p).1+k)%a) ∨ (step a e p).2=0:=by
        unfold step;split_ifs <;> simp_all
      rw [roofWord,roofWord,lift_comm eq]
      exact congrArg (List.cons (if p.2=0 then 1 else 0)) (ih (step a e p) (step_good ap ep pg) nxt (avoid_step v))
  by_cases good:e p.1=e ((p.1+k)%a)
  · exact Or.inr ⟨⟨Nat.mod_lt _ ap,good ▸ pg.2⟩,transfer n p pg (Or.inl good) v⟩
  · left
    induction n generalizing p with
    | zero=>rfl
    | succ n ih=>
      have bd:p.1∈bad a k e:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr pg.1,good⟩
      have outside:p∉anchors a k e:=v 0 (by omega)
      have nz:p.2≠0:=by intro z;apply outside;exact Finset.mem_biUnion.mpr ⟨p.1,bd,by cases p;simp_all⟩
      have small:p.2+1<e p.1:=by
        by_contra! no
        have eq:p.2=e p.1-1:=by have :=pg.2;omega
        apply outside;exact Finset.mem_biUnion.mpr ⟨p.1,bd,by cases p;simp_all⟩
      rw [roofWord,if_neg nz,List.replicate_succ]
      apply congrArg (List.cons 0)
      exact ih (step_good ap ep pg) (avoid_step v) (by simpa [step,small] using good)
end CollatzLib.CycleShape.OddRoof
