import CollatzLib.RowBudget
import CollatzLib.PoleGap

namespace CollatzLib.CycleShape
open Collatz
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

/-- Retain the entire primitive multiplier instead of charging just one
copy of the reduced logarithmic cost. -/
theorem RowReturn.full_cost_le {A:Nat} (w:RowReturn A):
    3*((w.g:ℝ)*rowCost A) ≤ ∑z∈w.odds,(1:ℝ)/z := by
  have gap:(3:Nat)^A<2^w.B:=by
    have p:=pow_gap w.hn w.hk w.ret
    rw [w.odd,w.half,pow_mul,pow_mul] at p
    by_contra! le
    exact (not_lt_of_ge (Nat.pow_le_pow_left le _)) p
  have lower:firstHalf A≤w.B:=(Nat.log2_lt (by positivity:3^A≠0)).mpr gap
  let rate:ℝ:=(w.B:ℝ)*Real.log 2-(A:ℝ)*Real.log 3
  have minrate:rowCost A≤rate:=by
    unfold rowCost rate
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast lower) (Real.log_nonneg (by norm_num))) _
  have id:=cycle_log_identity w.hn w.ret w.first
  rw [w.odd,w.half] at id;push_cast at id
  have full:(w.g:ℝ)*rate=∑z∈w.odds,Real.log ((3*(z:ℝ)+1)/(3*z)):=by
    dsimp only [rate];change _=∑z∈(oddValues w.k w.n).toFinset,_;nlinarith only [id]
  have pt (z:Nat)(hz:z∈w.odds):3*Real.log ((3*(z:ℝ)+1)/(3*z))≤1/z:=by
    obtain ⟨i,_,eq,_⟩:=oddValues_mem (List.mem_toFinset.mp hz)
    have pos:0<(z:ℝ):=by exact_mod_cast (eq ▸ iter_pos i w.hn : 0<z)
    have p:=Real.log_le_sub_one_of_pos (x:=(3*(z:ℝ)+1)/(3*z)) (by positivity)
    calc
      _ ≤ 3*((3*(z:ℝ)+1)/(3*z)-1) := by linarith
      _ = _ := by field_simp; ring
  calc
    _ ≤ 3*((w.g:ℝ)*rate):=by gcongr
    _ = _ := by rw [full,Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum pt

/-- A single budget for all distinct primitive cycles, *including* multiple
cycles in one reduced row. Their true vertex sets must be disjoint so
rotations or repeated traversals cannot be charged as different cycles. -/
theorem primitive_family_tail {ι:Type*} (s:Finset ι)(A:ι→Nat)(w:∀i,RowReturn (A i)) (R:Nat)
    (floor:∀i∈s,∀z∈(w i).odds,32^R≤z)
    (dis:(s:Set ι).PairwiseDisjoint (fun i=>(w i).odds)):
    3*(∑i∈s,((w i).g:ℝ)*rowCost (A i))≤packConst*packDecay^R:=by
  classical
  let U:=s.biUnion (fun i=>(w i).odds)
  have fl (z:Nat)(hz:z∈U):32^R≤z:=by
    obtain ⟨i,hi,zi⟩:=Finset.mem_biUnion.mp hz
    exact floor i hi z zi
  have per (z:Nat)(hz:z∈U):ShortPeriodic z:=by
    obtain ⟨i,_,zi⟩:=Finset.mem_biUnion.mp hz
    exact shortPeriodic_odd_member (w i).hn (w i).hk (w i).ret (List.mem_toFinset.mp zi)
  calc
    _ = ∑i∈s,3*(((w i).g:ℝ)*rowCost (A i)):=Finset.mul_sum ..
    _ ≤ ∑i∈s,∑z∈(w i).odds,(1:ℝ)/z:=Finset.sum_le_sum (fun i _=>(w i).full_cost_le)
    _ = ∑z∈U,(1:ℝ)/z:=(Finset.sum_biUnion dis).symm
    _ ≤ _:=periodic_harmonic_tail R U fl per

private theorem first_half_range {a:Nat}(p:0<a):a≤firstHalf a ∧ firstHalf a≤2*a:=by
  have z:(3:Nat)^a≠0:=by positivity
  have l:a≤(3^a).log2:=(Nat.le_log2 z).mpr (Nat.pow_le_pow_left (by decide:2≤3) a)
  have u:(3:Nat)^a<2^(2*a):=by
    rw [Nat.pow_mul];exact Nat.pow_lt_pow_left (by decide:3<2^2) (by omega)
  have h:=(Nat.log2_lt z).mpr u
  unfold firstHalf;omega

/-- Positive logarithm gap controls all sufficiently small reduced odd counts
uniformly. -/
theorem pole_row_cost {A k:Nat} (p:0<A)(size:A≤2^k):1 < (2:ℝ)^(156*k+630)*rowCost A:=by
  obtain ⟨lo,hi⟩:=first_half_range p
  exact Pole.one_pole_gap p lo hi size (rowCost_pos A)

/-- Polynomial weighted census, not one bound per row. Arbitrarily many
periods in a single row are permitted as input. The right side is charged
only once, even when the family contains many cycles and reduces to many rows. -/
theorem primitive_family_census {ι:Type*} (s:Finset ι)(A:ι→Nat)(w:∀i,RowReturn (A i)) (k R:Nat)
    (size:∀i∈s,A i ≤ 2^k)
    (floor:∀i∈s,∀z∈(w i).odds,32^R≤z)
    (dis:(s:Set ι).PairwiseDisjoint (fun i=>(w i).odds)):
    3*(∑i∈s,((w i).g:ℝ))≤(2:ℝ)^(156*k+630)*(packConst*packDecay^R):=by
  have term (i:ι) (hi:i∈s):((w i).g:ℝ) ≤ (2:ℝ)^(156*k+630)*(((w i).g:ℝ)*rowCost (A i)):=by
    have h:=cycle_has_odd (w i).hn (w i).hk (w i).ret
    rw [(w i).odd] at h
    have p:0<A i:=Nat.pos_of_mul_pos_right h
    have g:=mul_le_mul_of_nonneg_right (pole_row_cost p (size i hi)).le (Nat.cast_nonneg (α:=ℝ) (w i).g)
    nlinarith only [g]
  have sum:=Finset.sum_le_sum term
  rw [←Finset.mul_sum] at sum
  have base:=primitive_family_tail s A w R floor dis
  have bigger:=mul_le_mul_of_nonneg_left base (by positivity:0≤(2:ℝ)^(156*k+630))
  calc
    _ ≤ 3*((2:ℝ)^(156*k+630)*(∑i∈s,((w i).g:ℝ)*rowCost (A i))):=by linarith
    _ = (2:ℝ)^(156*k+630)*(3*(∑i∈s,((w i).g:ℝ)*rowCost (A i))):=by ring
    _ ≤ _:=bigger

end CollatzLib.CycleShape
