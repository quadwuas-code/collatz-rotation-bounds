import CollatzLib.SixApplyFinite
namespace CollatzLib.CycleShape.FiveRuns.Window
/-- A paid concrete list, before the uniform finite-index encoding.
The isolated term is the terminal boundary, omitted in the subset test. -/
structure RawPaid (a:Nat) where
 last:Mon
 body:List Mon
 arity_lo:2 ≤ body.length
 arity_hi:body.length ≤ 5
 pos:∀t,t∈last::body→0 < t.size
 sum_zero:last.val+(values body).sum=0
 nondeg:Clean (values body)
 odd:∃t,t∈last::body ∧ t.val.natAbs.Coprime 2
 pure:∃t,t∈last::body ∧ t.th=0
 cheap:∃t,t∈last::body ∧ 2^a*(last.size*factors body)^1000 < t.val.natAbs^1000
 cap:∀t,t∈last::body→t.val.natAbs≤2^(10*a)

noncomputable def RawPaid.indexed {a:Nat}(w:RawPaid a):Paid a w.body.length:=by
  let ts:Fin (w.body.length+1)→Mon:=Fin.cases w.last w.body.get
  have arr:List.ofFn ts=w.last::w.body:=by simp [ts,List.ofFn_succ,List.ofFn_get]
  have occurs (v:Mon):v∈w.last::w.body ↔ ∃i,ts i=v:=by rw [←arr,List.mem_ofFn]
  have present (i):ts i∈w.last::w.body:=(occurs _).mpr ⟨i,rfl⟩
  have terms:(List.ofFn (fun i:Fin w.body.length=>(ts i.succ).val))=values w.body:=by
    simp only [ts,Fin.cases_succ];change List.ofFn (Mon.val ∘ w.body.get)=values w.body
    rw [←List.map_ofFn (f:=w.body.get) (g:=Mon.val),List.ofFn_get];rfl
  have ss:(∑i,(ts i).val)=w.last.val+(values w.body).sum:=by
    rw [Fin.sum_univ_succ,←List.sum_ofFn,terms];rfl
  have fc:(∏i,(ts i).size)=w.last.size*factors w.body:=by
    rw [←List.prod_ofFn];change (List.ofFn (Mon.size ∘ ts)).prod=_
    rw [←List.map_ofFn (f:=ts) (g:=Mon.size),arr];rfl
  refine ⟨ts,w.arity_lo,w.arity_hi,fun i=>w.pos _ (present i),ss.trans w.sum_zero,by rw [terms];exact w.nondeg,?_,?_,?_,fun i=>w.cap _ (present i)⟩
  · obtain ⟨t,mt,h⟩:=w.odd;obtain ⟨i,rfl⟩:=(occurs _).mp mt;exact ⟨i,h⟩
  · obtain ⟨t,mt,h⟩:=w.pure;obtain ⟨i,rfl⟩:=(occurs _).mp mt;exact ⟨i,h⟩
  · obtain ⟨t,mt,h⟩:=w.cheap;obtain ⟨i,rfl⟩:=(occurs _).mp mt;exact ⟨i,by rw [fc];exact h⟩
end CollatzLib.CycleShape.FiveRuns.Window
