import CollatzLib.PeriodicHarmonic
namespace CollatzLib.CycleShape
open Collatz

/-- Unlike a pointwise minimum bound, this is the exact additive defect
of the odd orbit, including all positive summands. -/
theorem cycle_log_identity {n k : ℕ} (hn : 0<n) (ret : iterate k n=n)
    (first : ∀s,0<s → s<k → iterate s n≠n) :
    (halves (trace k n):ℝ)*Real.log 2-(oddSteps (trace k n):ℝ)*Real.log 3 =
      ∑z∈(oddValues k n).toFinset,Real.log ((3*(z:ℝ)+1)/(3*z)) := by
  let l:=oddValues k n
  let S:=l.toFinset
  have nodup : l.Nodup:=oddValues_nodup k n (fun _ hi _ hj he=>no_early_repetition ret first hi hj he)
  have sz:S.card=oddSteps (trace k n) := (List.toFinset_card_of_nodup nodup).trans (oddValues_length k n)
  have pos (z : ℕ) (hz:z∈S) : 0<z := by
    obtain ⟨i,_,eq,_⟩:=oddValues_mem (List.mem_toFinset.mp hz);exact eq ▸ iter_pos i hn
  have p1:∏z∈S,z=l.prod := by rw [List.prod_toFinset _ nodup];simp
  have p2:∏z∈S,(3*z+1)=(l.map (fun z=>3*z+1)).prod := List.prod_toFinset _ nodup
  have cycle : 2^halves (trace k n)*(∏z∈S,z)=∏z∈S,(3*z+1) := by rw [p1,p2];exact cycle_product hn ret
  have realC : (2:ℝ)^halves (trace k n)*(∏z∈S,(z:ℝ))=∏z∈S,(3*(z:ℝ)+1) := by
    have eq:=congrArg (fun z:ℕ => (z:ℝ)) cycle
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_prod,Nat.cast_add,Nat.cast_one] using eq
  have pz (z : ℕ) (hz:z∈S) : 0<(z:ℝ):=by exact_mod_cast pos z hz
  have ne0 : (∏z∈S,(z:ℝ))≠0 := (Finset.prod_pos pz).ne'
  have output := congrArg Real.log realC
  rw [Real.log_mul (by positivity) ne0,Real.log_pow,Real.log_prod (fun z hz=>(pz z hz).ne'),
      Real.log_prod (fun _ _=>by positivity)] at output
  have one (z : ℕ) (hz:z∈S) : Real.log ((3*(z:ℝ)+1)/(3*z))=
      Real.log (3*(z:ℝ)+1)-Real.log (z:ℝ)-Real.log 3 := by
    have z0:=pz z hz
    rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) z0.ne'];ring
  change _=∑z∈S,_
  rw [Finset.sum_congr rfl one,Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,sz]
  linarith

/-- Total logarithmic power gap is uniformly small at all high minima.
Crucially the upper bound contains NO full or reduced odd count. -/
theorem cycle_log_tail {n k R : ℕ} (hn : 0<n) (hk : 0<k) (ret : iterate k n=n)
    (first : ∀s,0<s → s<k → iterate s n≠n)
    (lo : ∀i<k,32^R≤ iterate i n) :
    3*((halves (trace k n):ℝ)*Real.log 2-(oddSteps (trace k n):ℝ)*Real.log 3)
      ≤ packConst*packDecay^R := by
  let S:=(oddValues k n).toFinset
  have floor (z : ℕ) (hz:z∈S) : 32^R≤z := by
    obtain ⟨i,hi,eq,_⟩:=oddValues_mem (List.mem_toFinset.mp hz);exact eq ▸ lo i hi
  have per (z : ℕ) (hz:z∈S) : ShortPeriodic z:=shortPeriodic_odd_member hn hk ret (List.mem_toFinset.mp hz)
  have short (z : ℕ) (hz:z∈S) : 3*Real.log ((3*(z:ℝ)+1)/(3*z))≤1/z := by
    have pos : 0<(z:ℝ) :=by exact_mod_cast lt_of_lt_of_le (Nat.pow_pos (a:=32) (by decide)) (floor z hz)
    have h:=Real.log_le_sub_one_of_pos (x:=(3*(z:ℝ)+1)/(3*z)) (by positivity)
    calc
      _ ≤ 3*((3*(z:ℝ)+1)/(3*z)-1) := by linarith
      _ = _ := by field_simp;ring
  rw [cycle_log_identity hn ret first,Finset.mul_sum]
  exact (Finset.sum_le_sum short).trans (periodic_harmonic_tail R S floor per)

/-- Linear-in-reciprocal-gap bound on the common count multiplier, with
an absolute constant, independent of A. The minimum can retain its saving. -/
theorem linear_multiplier_tail {A B g n k R : ℕ}
    (hn : 0<n) (hk : 0<k) (ret : iterate k n=n)
    (first : ∀s,0<s → s<k → iterate s n≠n) (lo : ∀i<k,32^R≤ iterate i n)
    (oa : oddSteps (trace k n)=A*g) (he : halves (trace k n)=B*g) :
    (3:ℝ)*g*((2:ℝ)^B-(3:ℝ)^A) ≤ packConst*packDecay^R*(2:ℝ)^B := by
  have h:=cycle_log_tail hn hk ret first lo
  rw [oa,he] at h;push_cast at h
  let U:ℝ:=2^B
  let V:ℝ:=3^A
  have up:0<U:=by dsimp [U];positivity
  have vp:0<V:=by dsimp [V];positivity
  have log_id : Real.log (U/V)=(B:ℝ)*Real.log 2-(A:ℝ)*Real.log 3 := by
    dsimp only [U,V];rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have p:=Real.one_sub_inv_le_log_of_pos (div_pos up vp)
  rw [inv_div,log_id] at p
  have q := mul_le_mul_of_nonneg_left p (show 0≤(3:ℝ)*g by positivity)
  have core : (3:ℝ)*g*(1-V/U)≤packConst*packDecay^R := q.trans (by nlinarith only [h])
  have f:=mul_le_mul_of_nonneg_right core up.le
  change 3*(g:ℝ)*(U-V)≤packConst*packDecay^R*U
  convert f using 1
  field_simp
end CollatzLib.CycleShape
