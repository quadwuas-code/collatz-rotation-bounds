import CollatzLib.TwoSlopeGrid
import CollatzLib.HighShellSum
import CollatzLib.RowBudget
namespace CollatzLib.CycleShape
open Collatz

/-- Simultaneous over *all* nonstandard odd periodic points, with no
upper orbit length or maximum-height premise. -/
theorem all_newOdd_harmonic_lt_four (S : Finset ℕ) (ns : ∀n∈S,NewOdd n) :
    ∑n∈S,(1:ℝ)/n<4 := by
  have cert:=verified_grid_b12_l2_k224_
  have use:=cert.2.finish (by decide) (H:=72*shellRate^28)
    (fun u a b=>newOdd_high_tail 28 (by decide) u a b) cert.1 S ns
  apply lt_of_le_of_lt use
  norm_num [shellRate]

theorem primitive_newOdds {n k : ℕ} (kp : 0<k) (ret : iterate k n=n) (ns : ¬Standard n) :
    ∀z∈(oddValues k n).toFinset,NewOdd z := by
  intro z hz
  obtain ⟨j,_,eq,odd⟩:=oddValues_mem (List.mem_toFinset.mp hz)
  have h : iterate k z=z := (reduced_at_odd_member ret (List.mem_toFinset.mp hz)).1
  refine ⟨odd,?_,k,kp,h⟩
  intro st
  apply ns
  apply standard_of_eventual kp ret (d:=j)
  rwa [eq]

/-- Pointwise log majorization, summed exactly once on a first return. -/
theorem logGap_le_recip {n k : ℕ} (pos : 0<n) (ret : iterate k n=n)
    (first : ∀s,0<s → s<k → iterate s n≠n) :
    3*((halves (trace k n):ℝ)*Real.log 2-(oddSteps (trace k n):ℝ)*Real.log 3)≤
      ∑z∈(oddValues k n).toFinset,(1:ℝ)/z := by
  rw [cycle_log_identity pos ret first,Finset.mul_sum]
  apply Finset.sum_le_sum;intro z hz
  obtain ⟨i,_,eq,_⟩:=oddValues_mem (List.mem_toFinset.mp hz)
  have zp : 0<(z:ℝ):=by exact_mod_cast (eq ▸ iter_pos i pos : 0<z)
  have p:=Real.log_le_sub_one_of_pos (x:=(3*(z:ℝ)+1)/(3*z)) (by positivity)
  calc
    _ ≤ 3*((3*(z:ℝ)+1)/(3*z)-1) := by linarith
    _ = _ := by field_simp;ring

private theorem log_two_floor : (2:ℝ)<3*Real.log 2 := by
  have p:=Real.one_sub_inv_le_log_of_pos (x:=(65:ℝ)/64) (by norm_num)
  have q:=Real.log_lt_log (x:=(65/64:ℝ)^44) (y:=2) (by positivity) (by norm_num)
  rw [Real.log_pow] at q
  norm_num at p q
  linarith

theorem cycle_at_most_two_halving_counts {n k : ℕ} (hn : 0<n) (kp : 0<k)
    (ret : iterate k n=n) (ns : ¬Standard n) (first : ∀s,0<s → s<k → iterate s n≠n) :
    let a:=oddSteps (trace k n)
    let b:=halves (trace k n)
    b=firstHalf a ∨ b=firstHalf a+1 := by
  let a:=oddSteps (trace k n)
  let b:=halves (trace k n)
  change b=firstHalf a ∨ b=firstHalf a+1
  have gap:3^a<2^b:=pow_gap hn kp ret
  have floor:firstHalf a≤b:=(Nat.log2_lt (by positivity : 3^a≠0)).mpr gap
  by_contra! away
  have big : firstHalf a+2≤b := by omega
  have slope:0<(firstHalf a:ℝ)*Real.log 2-(a:ℝ)*Real.log 3:=rowCost_pos a
  have l:=logGap_le_recip hn ret first
  have h:=all_newOdd_harmonic_lt_four _ (primitive_newOdds kp ret ns)
  change 3*((b:ℝ)*Real.log 2-(a:ℝ)*Real.log 3)≤_ at l
  have up: (firstHalf a:ℝ)+2≤b:=by exact_mod_cast big
  have h2:=mul_le_mul_of_nonneg_right up (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  nlinarith only [h2,l,h,slope,log_two_floor]

/-- Two distinct cycles cannot BOTH occupy the second exponent of their
respective (full odd count) rows. This uses one shared global budget. -/
theorem no_two_excess_cycles {n m k j : ℕ} (np:0<n) (mp:0<m) (kp:0<k) (jp:0<j)
    (nr:iterate k n=n) (mr:iterate j m=m) (nn:¬Standard n) (mn:¬Standard m)
    (nf:∀s,0<s → s<k → iterate s n≠n) (mf:∀s,0<s → s<j → iterate s m≠m)
    (dis : Disjoint (oddValues k n).toFinset (oddValues j m).toFinset) :
    halves (trace k n)≤firstHalf (oddSteps (trace k n)) ∨
    halves (trace j m)≤firstHalf (oddSteps (trace j m)) := by
  by_contra! both
  have rich {a b:ℕ} (x : firstHalf a<b) :
      3*Real.log 2<3*((b:ℝ)*Real.log 2-(a:ℝ)*Real.log 3) := by
    have s : 0<(firstHalf a:ℝ)*Real.log 2-(a:ℝ)*Real.log 3:=rowCost_pos a
    have sub:(firstHalf a:ℝ)+1≤b:=by exact_mod_cast x
    have up:=mul_le_mul_of_nonneg_right sub (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
    nlinarith only [s,up]
  let S:=(oddValues k n).toFinset
  let T:=(oddValues j m).toFinset
  have h:=all_newOdd_harmonic_lt_four (S∪T) (by
    intro z hz;rcases Finset.mem_union.mp hz with a|a
    · exact primitive_newOdds kp nr nn _ a
    · exact primitive_newOdds jp mr mn _ a)
  rw [Finset.sum_union dis] at h
  have l:=logGap_le_recip np nr nf
  have r:=logGap_le_recip mp mr mf
  change (∑z∈(oddValues k n).toFinset,(1:ℝ)/z)+(∑z∈(oddValues j m).toFinset,(1:ℝ)/z)<4 at h
  linarith only [l,r,h,rich both.1,rich both.2,log_two_floor]

end CollatzLib.CycleShape
