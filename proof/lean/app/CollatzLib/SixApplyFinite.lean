import CollatzLib.SixApplyTerms
namespace CollatzLib.CycleShape.FiveRuns.Window
/-- Arity n+1. Index zero is the discarded terminal boundary;
cleanliness of every subset omitting this term is equivalent to
absence of any proper vanishing subsum for a zero-sum tuple. -/
structure Paid (a n:Nat) where
  terms:Fin (n+1)→Mon
  arity_lo:2≤n
  arity_hi:n≤5
  pos:∀i,0 < (terms i).size
  sum_zero:(∑i,(terms i).val)=0
  clean:Clean (List.ofFn (fun i:Fin n=>(terms i.succ).val))
  odd:∃i,(terms i).val.natAbs.Coprime 2
  dyadic:∃j,(terms j).th=0
  cheap:∃i,2^a*(∏j,(terms j).size)^1000 < (terms i).val.natAbs^1000
  cap:∀i,(terms i).val.natAbs ≤ 2^(10*a)

def peak {ι:Type*}[Fintype ι](v:ι→ℤ):Nat:=Finset.univ.sup fun i=>(v i).natAbs

structure PrimitiveTuple (n:Nat) where
  v:Fin (n+1)→ℤ
  lo:2≤n
  hi:n≤5
  positive:∀i,0 < (v i).natAbs
  gcd_one:whole v=1
  total:(∑i,v i)=0
  nondeg:Clean (List.ofFn (fun i:Fin n=>v i.succ))
  rough_gap:∀r:Fin (n+1)→Nat,(∀i,(r i).Coprime 6 ∧ r i∣(v i).natAbs)→
    (∏i,r i)^10000 < (peak v)^9999

/-- Named finite-equation premise, no added axiom. It is the fixed
arities 3..6, primes {2,3}, exponent gap 1/10000 specialization of
Evertse's Corollary 1 (1984). -/
def FewTermBound:Prop:=∃C:Nat,∀n (t:PrimitiveTuple n),peak t.v≤C

theorem kernel_tuple {a n:Nat}(w:Paid a n):
    ∃z:PrimitiveTuple n,2^a < (peak z.v)^1000:=by
  let raw:=fun i=>(w.terms i).val
  let v:=prim raw;let d:=whole raw
  have rp (i:Fin (n+1)):0 < (raw i).natAbs:=by
    dsimp only [raw];rw [Mon.abs_eq];exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))) (w.pos i)
  obtain ⟨dp,pr⟩:=prim_gcd raw 0 (rp 0)
  have dpos:0 < d:=dp
  obtain ⟨t,sv⟩:=w.cheap
  let h:=(v t).natAbs
  have scale (i:Fin (n+1)):d*(v i).natAbs=(raw i).natAbs:=abs_scales raw i
  have vp (i:Fin (n+1)):0 < (v i).natAbs:=by
    have e:=scale i;have q:=rp i;by_contra! no;rw [Nat.eq_zero_of_le_zero no,Nat.mul_zero] at e;omega
  have ub:h ≤ 2^(10*a):=by
    calc h ≤ d*h:=by simpa using Nat.mul_le_mul_right h dpos
         _=(raw t).natAbs:=scale t
         _≤_:=w.cap t
  have hh:h ≤ peak v:=Finset.le_sup (f:=fun i=>(v i).natAbs) (Finset.mem_univ t)
  obtain ⟨o,odd⟩:=w.odd;obtain ⟨j,jp⟩:=w.dyadic
  have d2:d.Coprime 2:=odd.of_dvd_left (whole_dvd raw o)
  let V:=∏i,(w.terms i).size
  have saving:2^a*V^1000 < (d*h)^1000:=by rw [show d*h=(raw t).natAbs from scale t];exact sv
  have factor (i:Fin (n+1)):d*(v i).natAbs=2^(w.terms i).tw*3^(w.terms i).th*(w.terms i).size:=
    (scale i).trans (Mon.abs_eq _)
  have transfer (r:Fin (n+1)→Nat)(rough:∀i,(r i).Coprime 6 ∧ r i∣(v i).natAbs):
      2^a < h^1000 ∧ (∏i,r i)^10000 < h^9999:=by
    have paid:=full_content_paid j d d2 (fun i=>(v i).natAbs) (fun i=>(w.terms i).size)
      (fun i=>(w.terms i).tw) (fun i=>(w.terms i).th) r w.pos factor jp rough
    have rr:0 < ∏i,r i:=Finset.prod_pos (fun i _=>by
      have cp:=(rough i).1;by_contra! bad;rw [Nat.eq_zero_of_le_zero bad] at cp;exact (by decide:¬Nat.Coprime 0 6) cp)
    exact full_content_gap dpos rr paid saving ub
  have rough (r:Fin (n+1)→Nat)(z:∀i,(r i).Coprime 6 ∧ r i∣(v i).natAbs): (∏i,r i)^10000 < (peak v)^9999:=
    (transfer r z).2.trans_le (Nat.pow_le_pow_left hh _)
  let z:PrimitiveTuple n:=⟨v,w.arity_lo,w.arity_hi,vp,pr,prim_sum raw dp w.sum_zero,prim_tail raw w.clean,rough⟩
  exact ⟨z,(transfer (fun _=>1) (fun i=>⟨by decide,one_dvd _⟩)).1.trans_le (Nat.pow_le_pow_left hh _)⟩
end CollatzLib.CycleShape.FiveRuns.Window
