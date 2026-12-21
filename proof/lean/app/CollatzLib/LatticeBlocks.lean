import CollatzLib.SlopeRays
import CollatzLib.BlockDiameter
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

namespace CollatzLib.CycleShape
open Collatz

theorem boundaries_weighted {U V g M L : ℕ} (hvu : V≤U)
    (X T : ℕ→ℕ) (per : ∀i, X (i+g)=X i)
    (step : ∀i, U*X (i+1)=V*X i+T i) (off : ∀i,T i ≡ L [MOD M]) (i j : ℕ) :
    (U^g-V^g)*X i ≡ (U^g-V^g)*X j [MOD M] := by
  have st (k : ℕ) : (U:ZMod M)*↑(X (k+1))=V*(X k : ZMod M)+L := by
    have e:=congrArg (fun z : ℕ => (z:ZMod M)) (step k)
    push_cast at e
    rwa [(ZMod.natCast_eq_natCast_iff _ _ _).2 (off k)] at e
  have lift (t : ℕ) : (U:ZMod M)^t*((X (i+t):ZMod M)-X (j+t))=
      (V:ZMod M)^t*((X i:ZMod M)-X j) := by
    induction t with
    | zero => simp
    | succ t ih =>
      simp only [pow_succ,Nat.add_succ]
      linear_combination (U:ZMod M)^t*(st (i+t)-st (j+t))+(V:ZMod M)*ih
  have eh := lift g
  rw [per i,per j] at eh
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left hvu _),Nat.cast_pow,Nat.cast_pow]
  linear_combination eh

/-- No invertibility is assumed: the surviving boundary stride is exactly
the offset modulus divided by its gcd with the full power gap. -/
theorem boundaries_gcd_stride {U V g M L : ℕ} (hvu : V≤U) (hm : 0<M)
    (X T : ℕ→ℕ) (per : ∀i, X (i+g)=X i)
    (step : ∀i, U*X (i+1)=V*X i+T i) (off : ∀i,T i ≡ L [MOD M]) (i j : ℕ) :
    X i ≡ X j [MOD M / M.gcd (U^g-V^g)] :=
  Nat.ModEq.cancel_left_div_gcd hm (boundaries_weighted hvu X T per step off i j)

theorem boundaries_congruent {U V g M L : ℕ} (hvu : V≤U)
    (cop : (U^g-V^g).Coprime M) (X T : ℕ→ℕ) (per : ∀i, X (i+g)=X i)
    (step : ∀i, U*X (i+1)=V*X i+T i) (off : ∀i,T i ≡ L [MOD M]) (i j : ℕ) :
    X i ≡ X j [MOD M] :=
  Nat.ModEq.cancel_left_of_coprime cop.symm.gcd_eq_one (boundaries_weighted hvu X T per step off i j)

private theorem extrema_bounds {g U V L H lo hi : ℕ} (hg : 0<g) (hvu : V≤U)
    (X : ℕ→ℕ) (per : X g=X 0) (hlo : lo∈Finset.range g) (hhi : hi∈Finset.range g)
    (bot : ∀i∈Finset.range g,X lo≤X i) (top : ∀i∈Finset.range g,X i≤X hi)
    (steps : ∀i<g, V*X i+L≤U*X (i+1) ∧ U*X (i+1)≤V*X i+H) :
    L≤(U-V)*X lo ∧ (U-V)*X hi≤H := by
  have pred (j : ℕ) (hj : j<g) : ∃i<g,X (i+1)=X j := by
    by_cases h : j=0
    · subst j;exact ⟨g-1,by omega,by rwa [show g-1+1=g by omega]⟩
    · exact ⟨j-1,by omega,by rw [show j-1+1=j by omega]⟩
  obtain ⟨p,hp,ep⟩:=pred lo (Finset.mem_range.mp hlo)
  obtain ⟨q,hq,eq⟩:=pred hi (Finset.mem_range.mp hhi)
  have LL := (steps p hp).1
  have HH := (steps q hq).2
  rw [ep] at LL;rw [eq] at HH
  have al:=Nat.mul_le_mul_left V (bot p (Finset.mem_range.mpr hp))
  have ah:=Nat.mul_le_mul_left V (top q (Finset.mem_range.mpr hq))
  have vl:=Nat.mul_le_mul_right (X lo) hvu
  have vh:=Nat.mul_le_mul_right (X hi) hvu
  have low : L≤(U-V)*X lo := by rw [Nat.sub_mul];omega
  have high : (U-V)*X hi≤H := by rw [Nat.sub_mul];omega
  exact ⟨low,high⟩

/-- Extrema form the contraction interval. If they are separated, the full
modular stride M fits into that interval, not just a single integer unit. -/
theorem equal_if_thin_offsets {U V g L H M : ℕ} (hg : 0<g) (hvu : V≤U)
    (hnarrow : H-L<(U-V)*M) (X : ℕ→ℕ) (per : X g=X 0)
    (lat : ∀i<g,∀j<g, X i ≡ X j [MOD M])
    (steps : ∀i<g, V*X i+L≤U*X (i+1) ∧ U*X (i+1)≤V*X i+H) :
    ∀i<g, X i=X 0 := by
  have ne : (Finset.range g).Nonempty := ⟨0,Finset.mem_range.mpr hg⟩
  obtain ⟨lo,hlo,bot⟩ := Finset.exists_min_image (Finset.range g) X ne
  obtain ⟨hi,hhi,top⟩ := Finset.exists_max_image (Finset.range g) X ne
  obtain ⟨low,high⟩ := extrema_bounds hg hvu X per hlo hhi bot top steps
  have le := bot hi hhi
  have equ : X lo=X hi := by
    by_contra hne
    have hd := (Nat.modEq_iff_dvd' le).mp (lat lo (Finset.mem_range.mp hlo) hi (Finset.mem_range.mp hhi))
    have bound := Nat.le_of_dvd (show 0<X hi-X lo by omega) hd
    have hb:=Nat.mul_le_mul_left (U-V) bound
    rw [Nat.mul_sub] at hb;omega
  intro i hi
  have b := bot i (Finset.mem_range.mpr hi)
  have t := top i (Finset.mem_range.mpr hi)
  have b0:=bot 0 (Finset.mem_range.mpr hg)
  have t0:=top 0 (Finset.mem_range.mpr hg)
  omega

/-- Packing into residue slots improves the unconstrained diameter by the
full surviving modulus. This holds for arbitrary block-offset alphabets. -/
theorem strided_block_diameter {U V g L H M : ℕ} (hg : 0<g) (hvu : V≤U)
    (X : ℕ→ℕ) (per : X g=X 0) (inj : ∀i<g,∀j<g,X i=X j → i=j)
    (lat : ∀i<g,∀j<g, X i ≡ X j [MOD M])
    (steps : ∀i<g, V*X i+L≤U*X (i+1) ∧ U*X (i+1)≤V*X i+H) :
    (U-V)*((g-1)*M)≤H-L := by
  have ne : (Finset.range g).Nonempty := ⟨0,Finset.mem_range.mpr hg⟩
  obtain ⟨lo,hlo,bot⟩ := Finset.exists_min_image (Finset.range g) X ne
  obtain ⟨hi,hhi,top⟩ := Finset.exists_max_image (Finset.range g) X ne
  obtain ⟨low,high⟩ := extrema_bounds hg hvu X per hlo hhi bot top steps
  have divs (i : ℕ) (hi : i∈Finset.range g) : M∣X i-X lo :=
    (Nat.modEq_iff_dvd' (bot i hi)).mp (lat lo (Finset.mem_range.mp hlo) i (Finset.mem_range.mp hi))
  let rank (i : ℕ) := (X i-X lo)/M
  have hmap : Set.MapsTo rank (Finset.range g : Set ℕ) (Finset.range (rank hi+1) : Set ℕ) := by
    intro j hj
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (top j hj) _))
  have hinj : Set.InjOn rank (Finset.range g : Set ℕ) := by
    intro i h1 j h2 eq
    have e:=congrArg (fun z=>z*M) eq
    change (X i-X lo)/M*M=(X j-X lo)/M*M at e
    rw [Nat.div_mul_cancel (divs i h1),Nat.div_mul_cancel (divs j h2)] at e
    have l1:=bot i h1;have l2:=bot j h2
    exact inj i (Finset.mem_range.mp h1) j (Finset.mem_range.mp h2) (by omega)
  have card:=Finset.card_le_card_of_injOn _ hmap hinj
  simp only [Finset.card_range] at card
  have dist:=Nat.mul_le_mul_right M (show g-1≤rank hi by omega)
  change (g-1)*M≤(X hi-X lo)/M*M at dist
  rw [Nat.div_mul_cancel (divs hi hhi)] at dist
  have width:=Nat.mul_le_mul_left (U-V) dist
  rw [Nat.mul_sub] at width
  omega

theorem block_counts {n ell A B g : ℕ}
    (f : ∀i<g, let w:=trace ell (iterate (i*ell) n); oddSteps w=A ∧ halves w=B) :
    oddSteps (trace (g*ell) n)=A*g ∧ halves (trace (g*ell) n)=B*g := by
  induction g with
  | zero => simp [trace,oddSteps,halves]
  | succ g ih =>
    have e:=ih (fun i hi => f i (by omega))
    have last:=f g (by omega)
    rw [Nat.succ_mul,trace_add,odd_append,halves_append,last.1,last.2,e.1,e.2,Nat.mul_succ,Nat.mul_succ]
    exact ⟨rfl,rfl⟩

private theorem extend_periodic_shape {n ell g a b L H M : ℕ} (hg : 0<g) (ret : iterate (g*ell) n=n)
    (f : ∀i<g, let w:=trace ell (iterate (i*ell) n)
        oddSteps w=a ∧ halves w=b ∧ L≤offset w ∧ offset w≤H ∧ offset w ≡ L [MOD M]) :
    let X (i : ℕ) := iterate (i*ell) n
    let T (i : ℕ) := offset (trace ell (X i))
    (∀i,X (i+g)=X i) ∧ (∀i,2^b*X (i+1)=3^a*X i+T i) ∧
      (∀i,L≤T i ∧ T i≤H ∧ T i ≡ L [MOD M]) := by
  let X (i : ℕ) := iterate (i*ell) n
  let T (i : ℕ) := offset (trace ell (X i))
  have per (i : ℕ) : X (i+g)=X i := by dsimp [X];rw [Nat.add_mul,Nat.add_comm (i*ell),iter_add,ret]
  have mod (i : ℕ) : X i=X (i%g) := by
    have e : i*ell=(i/g)*(g*ell)+(i%g)*ell := by
      rw [←Nat.mul_assoc,←Nat.add_mul,Nat.mul_comm (i/g) g,Nat.add_comm (g*(i/g)),Nat.mod_add_div]
    change iterate (i*ell) n=_
    rw [e,iter_add,iterate_mul_period ret]
  have all (i : ℕ) : oddSteps (trace ell (X i))=a ∧ halves (trace ell (X i))=b ∧ L≤T i ∧ T i≤H ∧ T i ≡ L [MOD M] := by
    dsimp only [T];rw [mod i];exact f _ (Nat.mod_lt _ hg)
  have st (i : ℕ) : 2^b*X (i+1)=3^a*X i+T i := by
    obtain ⟨ha,hb,_⟩:=all i
    have hh:=affine ell (X i)
    rw [ha,hb] at hh
    have e : X (i+1)=iterate ell (X i) := by dsimp [X];rw [Nat.add_mul,one_mul,iter_add]
    rwa [e]
  exact ⟨per,st,fun i => (all i).2.2⟩

/-- An arbitrary cyclic arrangement of equal-count blocks cannot mix distinct
boundary states when the block offsets lie on a narrow residue lattice. -/
theorem thin_block_cycle {n ell g a b L H M : ℕ} (hg : 0<g) (ret : iterate (g*ell) n=n)
    (hgap : 3^a≤2^b) (hnarrow : H-L<(2^b-3^a)*M) (cop : ((2^b)^g-(3^a)^g).Coprime M)
    (f : ∀i<g, let w:=trace ell (iterate (i*ell) n)
        oddSteps w=a ∧ halves w=b ∧ L≤offset w ∧ offset w≤H ∧ offset w ≡ L [MOD M]) :
    ∀i<g,iterate (i*ell) n=n := by
  let X (i : ℕ) := iterate (i*ell) n
  let T (i : ℕ) := offset (trace ell (X i))
  obtain ⟨per,st,all⟩ := extend_periodic_shape hg ret f
  change ∀i,X (i+g)=X i at per
  change ∀i, 2^b*X (i+1)=3^a*X i+T i at st
  change ∀i, L≤T i ∧ T i≤H ∧ T i ≡ L [MOD M] at all
  have lat := boundaries_congruent hgap cop X T per st (fun i => (all i).2.2)
  have allsame : ∀i<g, X i=X 0 := by
    apply equal_if_thin_offsets hg hgap hnarrow X (by simpa using per 0) (fun i _ j _ => lat i j)
    intro i hi
    have ⟨l,u,_⟩:=all i
    constructor <;> rw [st] <;> omega
  intro i hi
  exact (allsame i hi).trans (by simp [X,iterate])

/-- All offsets may differ, but if they lie on one residue lattice the
first-return block count has a fully explicit bound involving the gcd of the
offset modulus with the full power gap. -/
theorem first_return_strided {n ell g a b L H M : ℕ} (hg : 0<g) (he : 0<ell) (hm : 0<M)
    (ret : iterate (g*ell) n=n) (hf : ∀s, 0<s → s<g*ell → iterate s n≠n)
    (hgap : 3^a≤2^b)
    (f : ∀i<g, let w:=trace ell (iterate (i*ell) n)
        oddSteps w=a ∧ halves w=b ∧ L≤offset w ∧ offset w≤H ∧ offset w ≡ L [MOD M]) :
    (2^b-3^a)*((g-1)*(M/M.gcd ((2^b)^g-(3^a)^g)))≤H-L := by
  let X (i : ℕ) := iterate (i*ell) n
  let T (i : ℕ) := offset (trace ell (X i))
  obtain ⟨per,st,all⟩ := extend_periodic_shape hg ret f
  change ∀i,X (i+g)=X i at per
  change ∀i,2^b*X (i+1)=3^a*X i+T i at st
  change ∀i,L≤T i ∧ T i≤H ∧ T i ≡ L [MOD M] at all
  have lat := boundaries_gcd_stride hgap hm X T per st (fun i => (all i).2.2)
  have inj : ∀i<g,∀j<g,X i=X j → i=j := by
    intro i hi j hj h
    exact Nat.mul_right_cancel he (no_early_repetition ret hf (Nat.mul_lt_mul_of_pos_right hi he) (Nat.mul_lt_mul_of_pos_right hj he) h)
  apply strided_block_diameter hg hgap X (by simpa using per 0) inj (fun i _ j _ => lat i j)
  intro i hi
  have ⟨l,u,_⟩ := all i
  constructor <;> rw [st] <;> omega

/-- For a binary offset alphabet with separation D, the common factor of D
and the full power gap cannot be smaller than (g−1) times the base gap. -/
theorem binary_gcd_lower {n ell g a b L D : ℕ} (hg : 0<g) (he : 0<ell) (hd : 0<D)
    (ret : iterate (g*ell) n=n) (hf : ∀s, 0<s → s<g*ell → iterate s n≠n)
    (hgap : 3^a≤2^b)
    (f : ∀i<g, let w:=trace ell (iterate (i*ell) n)
        oddSteps w=a ∧ halves w=b ∧ (offset w=L ∨ offset w=L+D)) :
    (2^b-3^a)*(g-1)≤D.gcd ((2^b)^g-(3^a)^g) := by
  let d:=D.gcd ((2^b)^g-(3^a)^g)
  have eql : D/d*d=D := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have pos : 0<D/d := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hd)
  have hh:=first_return_strided (n:=n) (a:=a) (b:=b) (L:=L) (H:=L+D) hg he hd ret hf hgap (by
    intro i hi
    obtain ⟨e1,e2,e⟩:= f i hi
    refine ⟨e1,e2,?_⟩
    rcases e with e|e <;> rw [e] <;> simp [Nat.ModEq])
  change (2^b-3^a)*((g-1)*(D/d))≤L+D-L at hh
  rw [Nat.add_sub_cancel_left] at hh
  apply (Nat.mul_le_mul_right_iff pos).mp
  calc
    _ = (2^b-3^a)*((g-1)*(D/d)) := by ring
    _ ≤ D := hh
    _ = d*(D/d) := by rw [Nat.mul_comm];exact eql.symm

/-- No nonstandard periodic trajectory can mix two equal-length block types
that differ at just one adjacent half/odd exchange. The number and placement
of the blocks are arbitrary. Either the cycle is standard or every block
starts at the same state (and hence its entire trace is the same). -/
theorem swap_alphabet_constant {n ell g : ℕ} (hn : 0<n) (he : 0<ell) (hg : 0<g)
    (ret : iterate (g*ell) n=n) (p t : List Bool)
    (words : ∀i<g, let w:=trace ell (iterate (i*ell) n)
      w=p++true::false::t ∨ w=p++false::true::t) :
    Standard n ∨ ∀i<g,iterate (i*ell) n=n := by
  by_cases hs : Standard n
  · exact Or.inl hs
  right
  let a:=oddSteps p+(oddSteps t+1)
  let b:=halves p+(halves t+1)
  let L:=offset (p++true::false::t)
  let M:=2^halves p*3^oddSteps t
  have hm : 0<M := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  have dat (i : ℕ) (hi : i<g) : let w:=trace ell (iterate (i*ell) n)
      oddSteps w=a ∧ halves w=b ∧ L≤offset w ∧ offset w≤L+M ∧ offset w ≡ L [MOD M] := by
    rcases words i hi with h|h
    · simp only [h,odd_append,halves_append,oddSteps,halves]
      change _ ∧ _ ∧ L≤L ∧ L≤L+M ∧ L ≡ L [MOD M]
      exact ⟨rfl,rfl,le_rfl,by omega,Nat.ModEq.refl _⟩
    · simp only [h,odd_append,halves_append,oddSteps,halves,adjacent_swap_offset]
      change _ ∧ _ ∧ L≤L+M ∧ L+M≤L+M ∧ L+M ≡ L [MOD M]
      exact ⟨rfl,rfl,by omega,le_rfl,by simp [Nat.ModEq]⟩
  obtain ⟨ha,hb⟩:=block_counts (n:=n) (ell:=ell) (g:=g) (fun i hi => ⟨(dat i hi).1,(dat i hi).2.1⟩)
  have hge:=pow_gap hn (Nat.mul_pos hg he) ret
  rw [ha,hb,pow_mul,pow_mul] at hge
  have gap : 3^a<2^b := by
    by_contra! h
    exact (not_lt_of_ge (Nat.pow_le_pow_left h g)) hge
  have many := ray_odd_lower hn (Nat.mul_pos hg he) ret hs ha hb
  have big : 1<2^b-3^a := by
    by_contra! h
    have h1 := gap_one_counts (show 0<a by omega) (show 2^b=3^a+1 by omega)
    omega
  have narrow : L+M-L<(2^b-3^a)*M := by
    have e:=Nat.mul_lt_mul_of_pos_right big hm
    simpa using e
  have cop : ((2^b)^g-(3^a)^g).Coprime M := by
    have cc:= gap_coprime (a:=a*g) (b:=b*g) (Nat.mul_pos (by omega) hg)
      (Nat.mul_pos (show 0<b by dsimp [b];omega) hg) (by rwa [pow_mul,pow_mul])
    simp only [pow_mul] at cc
    exact (cc.1.pow_right _).mul_right (cc.2.pow_right _)
  exact thin_block_cycle hg ret gap.le narrow cop dat

end CollatzLib.CycleShape
