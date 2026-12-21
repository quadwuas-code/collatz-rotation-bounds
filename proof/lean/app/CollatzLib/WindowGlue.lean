import CollatzLib.FiveRunSizes
namespace CollatzLib.CycleShape.FiveRuns
namespace Window
/-- Choose exactly k entries, respecting positions even for duplicate
values. For an equation whose last term cancels the sum of this list,
no nonempty zero choice here is exactly nondegeneracy of the equation. -/
inductive Selection : List ℤ→Nat→ℤ→Prop
| nil:Selection [] 0 0
| skip {xs k z}(p:Selection xs k z)(x:ℤ):Selection (x::xs) k z
| take {xs k z}(p:Selection xs k z)(x:ℤ):Selection (x::xs) (k+1) (x+z)
def Clean (l:List ℤ):Prop:=∀k,0 < k→¬Selection l k 0

theorem select_scaled {xs:List ℤ}{c z:ℤ}{k:Nat}
    (h:Selection (xs.map (fun x=>c*x)) k z):∃w,Selection xs k w ∧ z=c*w:=by
  induction xs generalizing k z with
  | nil=>
    cases h;exact ⟨0,.nil,by ring⟩
  | cons x xs ih=>
    cases h with
    | skip hp=>
      obtain ⟨w,sel,eq⟩:=ih hp
      exact ⟨w,.skip sel x,eq⟩
    | take hp=>
      obtain ⟨w,sel,eq⟩:=ih hp
      exact ⟨x+w,.take sel x,by rw [eq];ring⟩

theorem clean_scaled {xs:List ℤ}{c:ℤ}(clean:Clean xs)(cn:c≠0):
    Clean (xs.map (fun x=>c*x)):=by
  intro k kp h;obtain ⟨w,sel,eq⟩:=select_scaled h
  have z:w=0:= (mul_eq_zero.mp eq.symm).resolve_left cn
  exact clean k kp (z ▸ sel)

theorem all_divisible {xs:List ℤ}{c z:ℤ}{k:Nat}(h:Selection (xs.map (fun x=>c*x)) k z):c∣z:=by
  obtain ⟨w,sel,eq⟩:=select_scaled h;exact ⟨w,eq⟩

theorem split_front {x z:ℤ}{xs:List ℤ}{k:Nat}(h:Selection (x::xs) k z):
    (Selection xs k z) ∨ ∃l y,Selection xs l y ∧ k=l+1 ∧ z=x+y:=by
  cases h with
  | skip h=>exact Or.inl h
  | take h=>exact Or.inr ⟨_,_,h,rfl,rfl⟩

/-- The only needed new cancellation check is modulo the power of 3
introduced by the appended panel. Its residual pair is oppositely signed.
The terminal boundary is intentionally *not* in the list. -/
theorem glue {xs:List ℤ}{C E F:ℤ}(old:Clean xs)(cn:C≠0)
    (e:¬C∣E)(f:¬C∣F)(ef:¬C∣E+F):
    Clean (E::F::xs.map (fun x=>C*x)):=by
  intro k kp h
  rcases split_front h with absent|⟨l,y,sel,kl,zy⟩
  · rcases split_front absent with none|⟨l,y,tail,kl,zy⟩
    · exact clean_scaled old cn k kp none
    · obtain ⟨w,eq⟩:=all_divisible tail
      exact f ⟨-w,by rw [eq] at zy;linear_combination -zy⟩
  · rcases split_front sel with absent|⟨l',y',tail,kl',zy'⟩
    · obtain ⟨w,eq⟩:=all_divisible absent
      exact e ⟨-w,by rw [eq] at zy;linear_combination -zy⟩
    · obtain ⟨w,eq⟩:=all_divisible tail
      exact ef ⟨-w,by rw [zy',eq] at zy;linear_combination -zy⟩

end Window
end CollatzLib.CycleShape.FiveRuns
