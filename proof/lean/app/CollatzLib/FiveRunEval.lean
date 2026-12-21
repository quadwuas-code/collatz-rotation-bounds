import CollatzLib.FiveRunFast
namespace CollatzLib.CycleShape.FiveRuns
theorem val_u_lt (i:Nat)(h:i<28)(x:Point):val (u i) x=x ⟨i,h⟩:=by
  unfold val u
  have f:(fun j:Fin 28=>(↑(if j.val=i then (1:ℤ) else 0):ℝ)*x j)=
      (fun j=>if j=⟨i,h⟩ then x ⟨i,h⟩ else 0):=by
    funext j;by_cases eq:j=⟨i,h⟩
    · subst j;simp
    · have ne:j.val≠i:=by intro bad;apply eq;exact Fin.ext bad
      simp [eq,ne]
  rw [f];simp
theorem val_unit (i:Nat)(x:Point):val (u i) x=if h:i<28 then x ⟨i,h⟩ else 0:=by
  split_ifs with h
  · exact val_u_lt i h x
  · unfold val u
    apply Finset.sum_eq_zero;intro j _
    have ne:j.val≠i:=by have :=j.isLt;omega
    simp [ne]
theorem val_sub (f g:Form)(x:Point):val (f-g) x=val f x-val g x:=by
  rw [sub_eq_add_neg,val_add,val_neg];ring
theorem val_sum (ls:List Form)(x:Point):val ls.sum x=(ls.map (fun v=>val v x)).sum:=by
  induction ls with
  | nil=>simp [val_zero]
  | cons h t ih=>simp only [List.sum_cons,List.map_cons,val_add,ih]
theorem in_rowAt {s:Pattern}{x:Point}(good:∀v∈rows s,0≤val v x)(i:Nat)(sm:i<85):
    0≤val (rowAt s i) x:=good _ (List.mem_of_getElem? (rowAt_correct s i sm))
end CollatzLib.CycleShape.FiveRuns
