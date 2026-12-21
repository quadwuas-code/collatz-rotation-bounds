import CollatzLib.DyadicLiftOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace CollatzLib.CycleShape
open Collatz

private theorem path_comparison {A i j : ℕ} (f c : ℕ → ℤ) (ij : i ≤ j) (ja : j ≤ A)
    (d : ∀t<A, f (t+1)-f t ≤ c (t+1)-c t) : f j-f i ≤ c j-c i := by
  induction j, ij using Nat.le_induction with
  | base => omega
  | succ j ij ih =>
    have z:=ih (by omega)
    have u:=d j (by omega)
    omega

/-- A closed integral walk that visits every residue mod g must spend
at least g-1 units of upwards displacement. The charge c(t+1)-c(t)
may dominate rather than equal the actual positive increment. -/
theorem residue_walk_price {A g : ℕ} (ap:0<A) (gp:0<g) (w c : ℕ → ℤ)
    (closed:w A=w 0)
    (nonneg:∀t<A,c t≤c (t+1))
    (bound:∀t<A,w (t+1)-w t≤c (t+1)-c t)
    (covers:∀z:ℤ,∃i<A,(g:ℤ) ∣ w i-z) :
    (g:ℤ)-1 ≤ c A-c 0 := by
  classical
  let vals:Finset ℤ := (Finset.range A).image w
  have full:vals.Nonempty:=⟨w 0,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr ap,rfl⟩⟩
  let m:=vals.min' full
  obtain ⟨i,im,eq⟩ := Finset.mem_image.mp (vals.min'_mem full)
  have ia:i<A:=Finset.mem_range.mp im
  change w i=m at eq
  obtain ⟨j,ja,k,hk⟩:=covers (m-1)
  have low:m≤w j:=Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr ja,rfl⟩)
  have gpos:0<(g:ℤ):=by exact_mod_cast gp
  have pos:0<k:=by
    by_contra! h
    have neg:=mul_nonpos_of_nonneg_of_nonpos gpos.le h
    omega
  have mul:(g:ℤ) ≤ (g:ℤ)*k:=by
    calc _=(g:ℤ)*1:=by ring
         _≤_:=mul_le_mul_of_nonneg_left (by omega) gpos.le
  have cm (u v:ℕ) (uv:u≤v) (va:v≤A):c u≤c v:=by
    induction v,uv using Nat.le_induction with
    | base => rfl
    | succ v hv ih => exact (ih (by omega)).trans (nonneg v (by omega))
  have cap:w j-w i ≤ c A-c 0:=by
    rcases le_total i j with ij|ji
    · have u:=path_comparison w c ij ja.le bound
      have v:=cm 0 i (by omega) ia.le
      have z:=cm j A ja.le le_rfl
      omega
    · have u:=path_comparison w c (show 0≤j by omega) ja.le bound
      have v:=path_comparison w c (show i≤A by omega) le_rfl bound
      have z:=cm j i ji ia.le
      omega
  omega

end CollatzLib.CycleShape

namespace CollatzLib.CycleShape
/-- The numerical index of a point in a finite list with distinct rational coordinates. -/
def crossingRank (a:ℕ) (M:ℕ → ℚ) (i:ℕ) : ℕ :=
  ((Finset.range a).filter fun j=>M j<M i).card

theorem crossingRank_full {a:ℕ} (M:ℕ → ℚ)
    (inj:∀i<a,∀j<a,M i=M j → i=j) :
    ∀k<a,∃i<a,crossingRank a M i=k := by
  classical
  have lt (i:ℕ) (h:i<a):crossingRank a M i<a:=by
    have z:=Finset.card_lt_card ((Finset.filter_ssubset (p:=fun j=>M j<M i) (s:=Finset.range a)).mpr
        ⟨i,Finset.mem_range.mpr h,lt_irrefl (M i)⟩)
    simpa [crossingRank] using z
  have grows (i j:ℕ) (hi:i<a) (less:M i<M j): crossingRank a M i < crossingRank a M j := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro k hk; rcases Finset.mem_filter.mp hk with ⟨ka,kv⟩
      exact Finset.mem_filter.mpr ⟨ka,kv.trans less⟩
    · intro eq
      have mem:i∈(Finset.range a).filter (fun k=>M k<M j):=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,less⟩
      rw [←eq] at mem
      exact lt_irrefl _ (Finset.mem_filter.mp mem).2
  let f:Fin a → Fin a:=fun i=>⟨crossingRank a M i.val,lt _ i.isLt⟩
  have fi:Function.Injective f:=by
    intro i j e
    have er:crossingRank a M i.val=crossingRank a M j.val:=congrArg Fin.val e
    rcases lt_trichotomy (M i.val) (M j.val) with h|h|h
    · have:=grows _ _ i.isLt h;omega
    · exact Fin.ext (inj _ i.isLt _ j.isLt h)
    · have:=grows _ _ j.isLt h;omega
  intro k ka
  obtain ⟨i,eq⟩:=Finite.surjective_of_injective fi ⟨k,ka⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val eq⟩

/-- A cyclic order-charge bound. t is the integer rise in the lift at a
single transition, rank is a permutation on the orbit and C charges
upwards rank errors. This version makes no monotonicity assumption. -/
theorem cyclic_rank_charge {a b g:ℕ} (ap:0<a) (gp:0<g) (ga:g∣a) (gb:g∣b)
    (rank:ℕ → ℕ) (t C:ℕ → ℤ) (back:rank a=rank 0)
    (full:∀r<a,∃i<a,rank i=r) (sum:∑i∈Finset.range a,t i=(b:ℤ))
    (cn:∀i<a,0≤C i)
    (charge:∀i<a,(a:ℤ)*t i +rank (i+1)-rank i-b≤C i) :
    (g:ℤ)-1 ≤ ∑i∈Finset.range a,C i := by
  let w (i:ℕ):ℤ:=(rank i:ℤ)-rank 0+(a:ℤ)*(∑j∈Finset.range i,t j)-(b:ℤ)*i
  let c (i:ℕ):ℤ:=∑j∈Finset.range i,C j
  have result:=residue_walk_price ap gp w c (by simp [w,back,sum];ring)
      (by intro i hi;dsimp [c];rw [Finset.sum_range_succ];have:=cn i hi;omega)
      (by intro i hi;dsimp [w,c];simp only [Finset.sum_range_succ, Nat.cast_succ];
          linarith only [charge i hi]) ?_
  · simpa [c] using result
  · intro z
    have gpos:0<(g:ℤ):=by exact_mod_cast gp
    let rem:ℤ:=(z+(rank 0:ℤ))%g
    have nonneg:0≤rem:=Int.emod_nonneg _ gpos.ne'
    have small:rem<(g:ℤ):=Int.emod_lt_of_pos _ gpos
    have re:((rem.toNat:ℕ):ℤ)=rem:=Int.toNat_of_nonneg nonneg
    have smallN:rem.toNat<g:=by omega
    obtain ⟨i,ia,ir⟩:=full rem.toNat (smallN.trans_le (Nat.le_of_dvd ap ga))
    refine ⟨i,ia,?_⟩
    have div:(g:ℤ)∣rem-(z+rank 0):=Int.dvd_emod_sub_self
    have da:(g:ℤ)∣(a:ℤ):=Int.natCast_dvd_natCast.mpr ga
    have db:(g:ℤ)∣(b:ℤ):=Int.natCast_dvd_natCast.mpr gb
    have H:=dvd_sub (dvd_add div (dvd_mul_of_dvd_left da (∑j∈Finset.range i,t j))) (dvd_mul_of_dvd_left db (i:ℤ))
    convert H using 1
    dsimp [w];rw [ir,re];ring

end CollatzLib.CycleShape
