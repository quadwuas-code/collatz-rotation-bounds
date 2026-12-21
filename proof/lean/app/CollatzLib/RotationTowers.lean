import CollatzLib.GiantValuation
namespace CollatzLib.CycleShape.ValuationDistance
open Collatz

/-- Visit the L initial sites, looking q phases ahead on a circular word. -/
def marks (f:Nat→Nat)(a L q:Nat):Finset Nat:=
  (Finset.range L).filter (fun j=>f (j%a)≠f ((j+q)%a))

private theorem crossed (f:Nat→Nat)(a j k r:Nat)(diff:f (j%a)≠f ((j+r*k)%a)):
    ∃t,t<r ∧ f ((j+t*k)%a)≠f ((j+(t+1)*k)%a):=by
  induction r with
  | zero=>simp at diff
  | succ r ih=>
    by_cases p:f (j%a)=f ((j+r*k)%a)
    · exact ⟨r,by omega,p ▸ diff⟩
    · obtain ⟨t,lt,dl⟩:=ih p;exact ⟨t,by omega,dl⟩

private theorem separation {a k L j i t u:Nat}(la:L≤a)(jl:j<L)(il:i<L)(tu:t<u)
    (lower:L≤((u-t)*k)%a)(upper:((u-t)*k)%a+L≤a)
    (eq:(j+t*k)%a=(i+u*k)%a):False:=by
  have id:i+u*k=(i+(u-t)*k)+t*k:=by rw [←Nat.sub_add_cancel tu.le] at eq ⊢ <;> simp [Nat.add_mul,Nat.add_assoc]
  have h:j≡i+(u-t)*k [MOD a]:=Nat.ModEq.add_right_cancel' (t*k) (id ▸ eq)
  have e:j%a=(i+((u-t)*k)%a)%a:=by rw [Nat.add_mod_mod];exact h
  rw [Nat.mod_eq_of_lt (jl.trans_le la),Nat.mod_eq_of_lt (by omega)] at e;omega

/-- Between successive modular closest returns, each k-mismatch can
charge at most one local q-mismatch; the multiplicity is 1, NOT r.
No restriction on the shift order, alphabet or mismatch amplitudes. -/
theorem packed_shift_marks (f:Nat→Nat){a L k r q:Nat}(ap:0<a)(la:L≤a)(rq:r*k%a=q)
    (spacing:∀t,0<t→t<r→ L≤t*k%a ∧ t*k%a+L≤a):
    (marks f a L q).card≤(marks f a a k).card:=by
  classical
  let S:=marks f a L q;let B:=marks f a a k
  have ws (j:Nat):∃t,j∈S→t<r ∧ (j+t*k)%a∈B:=by
    by_cases in_:j∈S
    · have p:=Finset.mem_filter.mp in_
      have diff:f (j%a)≠f ((j+r*k)%a):=by rw [←Nat.add_mod_mod j (r*k),rq];exact p.2
      obtain ⟨t,tr,m⟩:=crossed f a j k r diff
      refine ⟨t,fun _=>⟨tr,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ ap),?_⟩⟩⟩
      rw [Nat.mod_mod,Nat.mod_add_mod,show j+t*k+k=j+(t+1)*k by ring];exact m
    · exact ⟨0,fun h=>False.elim (in_ h)⟩
  choose t spec using ws
  let code:=fun j=>(j+t j*k)%a
  have maps:Set.MapsTo code (S:Set Nat) (B:Set Nat):=fun j hj=>(spec j hj).2
  have one:Set.InjOn code (S:Set Nat):=by
    intro i ii j jj eq
    have il:=Finset.mem_range.mp (Finset.mem_filter.mp ii).1
    have jl:=Finset.mem_range.mp (Finset.mem_filter.mp jj).1
    have it:=(spec i ii).1;have jt:=(spec j jj).1
    by_cases e:t i=t j
    · change (i+t i*k)%a=(j+t j*k)%a at eq;rw [e] at eq
      have h:=Nat.ModEq.add_right_cancel' (t j*k) eq
      change i%a=j%a at h
      exact (Nat.mod_eq_of_lt (il.trans_le la)).symm.trans (h.trans (Nat.mod_eq_of_lt (jl.trans_le la)))
    · rcases lt_or_gt_of_ne e with low|low
      · obtain ⟨p,q'⟩:=spacing (t j-t i) (by omega) (by omega)
        exact False.elim (separation la il jl low p q' eq)
      · obtain ⟨p,q'⟩:=spacing (t i-t j) (by omega) (by omega)
        exact False.elim (separation la jl il low p q' eq.symm)
  exact Finset.card_le_card_of_injOn _ maps one

private theorem count_match_sites (L x y:Nat):oddHamming L x y=
    ((Finset.range L).filter (fun j=>hopExp (hopIter j x)≠hopExp (hopIter j y))).card:=by
  induction L with
  | zero=>simp [oddHamming]
  | succ L ih=>
    rw [ham_append L 1,ih,Finset.card_filter,Finset.card_filter,Finset.sum_range_succ]
    simp only [oddHamming,Nat.add_zero]
    by_cases e:hopExp (hopIter L x)=hopExp (hopIter L y) <;> simp [e]

theorem true_marks {a x:Nat}(back:hopIter a x=x)(L k:Nat):
    oddHamming L x (hopIter k x)=(marks (fun j=>hopExp (hopIter j x)) a L k).card:=by
  rw [count_match_sites];congr 1
  ext j;simp only [marks,Finset.mem_filter,odd_clock_wrap back,←(hop_chain ..).1,Nat.add_comm k j]
end CollatzLib.CycleShape.ValuationDistance
