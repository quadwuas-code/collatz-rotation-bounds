import CollatzLib.RowWitness
namespace CollatzLib.CycleShape
open Collatz

/-- Minimal positive logarithmic excess in a reduced slope row, whether
the row is occupied or not. -/
noncomputable def rowCost (A : ℕ) : ℝ := (firstHalf A:ℝ)*Real.log 2-(A:ℝ)*Real.log 3

theorem rowCost_pos (A : ℕ) : 0<rowCost A := by
  have p:=Nat.lt_of_sub_pos (rowGap_pos A)
  have pp:(3:ℝ)^A<(2:ℝ)^firstHalf A := by exact_mod_cast p
  have q:=Real.log_lt_log (by positivity) pp
  rw [Real.log_pow,Real.log_pow] at q;exact sub_pos.mpr q

theorem RowReturn.cost_le {A : ℕ} (w : RowReturn A) :
    3*rowCost A ≤ ∑z∈w.odds,(1:ℝ)/z := by
  let V:=3^A
  let U:=2^w.B
  have gap : V<U := by
    have p:=pow_gap w.hn w.hk w.ret;rw [w.odd,w.half,pow_mul,pow_mul] at p
    by_contra! le;exact (not_lt_of_ge (Nat.pow_le_pow_left le _)) p
  have lower : firstHalf A≤w.B := (Nat.log2_lt (show V≠0 by positivity)).mpr gap
  let rate:ℝ:=(w.B:ℝ)*Real.log 2-(A:ℝ)*Real.log 3
  have minrate : rowCost A≤rate := by
    unfold rowCost rate
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by exact_mod_cast lower) (Real.log_nonneg (by norm_num))) _
  have nonneg:0≤rate:=(rowCost_pos A).le.trans minrate
  have big : (1:ℝ)≤w.g:=by exact_mod_cast w.hg
  have boost : rate≤(w.g:ℝ)*rate := le_mul_of_one_le_left nonneg big
  have id:=cycle_log_identity w.hn w.ret w.first
  rw [w.odd,w.half] at id;push_cast at id
  have full : (w.g:ℝ)*rate=∑z∈w.odds,Real.log ((3*(z:ℝ)+1)/(3*z)) := by
    dsimp only [rate];change _=∑z∈(oddValues w.k w.n).toFinset,_;nlinarith only [id]
  have pt (z : ℕ) (hz:z∈w.odds) : 3*Real.log ((3*(z:ℝ)+1)/(3*z))≤1/z := by
    obtain ⟨i,_,eq,_⟩:=oddValues_mem (List.mem_toFinset.mp hz)
    have pos:0<(z:ℝ):=by exact_mod_cast (eq ▸ iter_pos i w.hn : 0<z)
    have p:=Real.log_le_sub_one_of_pos (x:=(3*(z:ℝ)+1)/(3*z)) (by positivity)
    calc
      _ ≤ 3*((3*(z:ℝ)+1)/(3*z)-1) := by linarith
      _ = _ := by field_simp;ring
  calc
    _ ≤ 3*((w.g:ℝ)*rate) := by linarith [minrate.trans boost]
    _ = _ := by rw [full,Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum pt

/-- A single, global budget controls the total row excess of ANY finite
collection of occupied reduced rows. This is stronger than a one-row
test, but does not imply that the set of occupied rows is empty. -/
theorem occupied_row_budget (S : Finset ℕ) (hit : ∀A∈S,fastRow A=true) :
    3*(∑A∈S,rowCost A) ≤ packConst*packDecay := by
  classical
  let w (i : S) : RowReturn i.val := Classical.choice (rowReturn_nonempty (hit _ i.property))
  let U:=S.attach.biUnion (fun i=>(w i).odds)
  have dis : (S.attach : Set S).PairwiseDisjoint (fun i=>(w i).odds) := by
    intro i _ j _ ne
    exact (w i).disjoint (w j) (fun eq=>ne (Subtype.ext eq))
  have floor (z:ℕ) (hz:z∈U) : 32^1≤z := by
    obtain ⟨i,_,iz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨j,jk,je,_⟩:=oddValues_mem (List.mem_toFinset.mp iz)
    simpa only [pow_one,je] using (minimum_of_verified_basin (w i).hn (w i).hk (w i).ret (w i).ns basin32 j jk)
  have per (z:ℕ) (hz:z∈U) : ShortPeriodic z := by
    obtain ⟨i,_,iz⟩:=Finset.mem_biUnion.mp hz
    exact shortPeriodic_odd_member (w i).hn (w i).hk (w i).ret (List.mem_toFinset.mp iz)
  calc
    _ = ∑i∈S.attach,3*rowCost i.val := by rw [←Finset.mul_sum,Finset.sum_attach]
    _ ≤ ∑i∈S.attach,∑z∈(w i).odds,(1:ℝ)/z := Finset.sum_le_sum (fun i _=>(w i).cost_le)
    _ = ∑z∈U,(1:ℝ)/z := (Finset.sum_biUnion dis).symm
    _ ≤ _ := by simpa only [pow_one] using periodic_harmonic_tail 1 U floor per

end CollatzLib.CycleShape
