import CollatzLib.OneSlopeBundle
import CollatzLib.TwoSlopeResult
namespace CollatzLib.CycleShape
open Collatz
set_option exponentiation.threshold 2000

theorem all_newOdd_harmonic_single (S : Finset ℕ) (ns : ∀z∈S,NewOdd z) :
    ∑z∈S,(1:ℝ)/z<207/100 := by
  have cert:=verified_grid_s3_b17_l8_k272_
  have use:=cert.2.finish (by decide) (H:=72*shellRate^34)
    (fun u a b=>newOdd_high_tail 34 (by decide) u a b) cert.1 S ns
  apply lt_of_le_of_lt use
  norm_num [shellRate]

theorem single_log_two : (207:ℝ)/100<3*Real.log 2 := by
  have p:=Real.one_sub_inv_le_log_of_pos (x:=(513:ℝ)/512) (by norm_num)
  have q:=Real.log_lt_log (x:=(513/512:ℝ)^355) (y:=2) (by positivity) (by norm_num)
  rw [Real.log_pow] at q
  norm_num at p q
  linarith

theorem firstHalf_character {a b : ℕ}
    (lo:0<(b:ℝ)*Real.log 2-(a:ℝ)*Real.log 3)
    (hi:(b:ℝ)*Real.log 2-(a:ℝ)*Real.log 3<Real.log 2) : b=firstHalf a := by
  have slope : 0<(firstHalf a:ℝ)*Real.log 2-(a:ℝ)*Real.log 3:=rowCost_pos a
  have gap:3^a<2^b := by
    by_contra! no
    have c : (2:ℝ)^b≤3^a:=by exact_mod_cast no
    have h:=Real.log_le_log (by positivity) c
    rw [Real.log_pow,Real.log_pow] at h;linarith
  have le:firstHalf a≤b:=(Nat.log2_lt (by positivity : 3^a≠0)).mpr gap
  by_contra! ne
  have up:(firstHalf a:ℝ)+1≤b:=by exact_mod_cast (show firstHalf a+1≤b by omega)
  have h:=mul_le_mul_of_nonneg_right up (Real.log_nonneg (by norm_num : (1:ℝ)≤2))
  nlinarith only [slope,h,hi]

/-- No upper period or maximum restriction: for a hypothetical nonstandard
first-return cycle, there is exactly ONE possible halving count for its
full odd-step count. -/
theorem primitive_single_exponent {n k : ℕ} (hn:0<n) (kp:0<k) (ret:iterate k n=n)
    (ns:¬Standard n) (first:∀s,0<s → s<k → iterate s n≠n) :
    halves (trace k n)=firstHalf (oddSteps (trace k n)) := by
  have l:=logGap_le_recip hn ret first
  have cap:=all_newOdd_harmonic_single _ (primitive_newOdds kp ret ns)
  have g:=pow_gap hn kp ret
  have gr:(3:ℝ)^oddSteps (trace k n)<(2:ℝ)^halves (trace k n):=by exact_mod_cast g
  have h:=Real.log_lt_log (by positivity) gr
  rw [Real.log_pow,Real.log_pow] at h
  apply firstHalf_character (sub_pos.mpr h)
  linarith only [l,cap,single_log_two]

/-- Without duplicating cycles, even the SUM of their full halving counts
is the first admissible exponent for the SUM of their odd counts. -/
theorem disjoint_cycles_single_exponent {ι : Type*} [DecidableEq ι] (S:Finset ι) (non:S.Nonempty)
    (n k : ι→ℕ) (hn:∀i∈S,0<n i) (kp:∀i∈S,0<k i)
    (ret:∀i∈S,iterate (k i) (n i)=n i) (ns:∀i∈S,¬Standard (n i))
    (first:∀i∈S,∀s,0<s → s<k i → iterate s (n i)≠n i)
    (dis:(S:Set ι).PairwiseDisjoint (fun i=>(oddValues (k i) (n i)).toFinset)) :
    (∑i∈S,halves (trace (k i) (n i)))=firstHalf (∑i∈S,oddSteps (trace (k i) (n i))) := by
  classical
  let Z (i:ι):=(oddValues (k i) (n i)).toFinset
  let H (i:ι):ℝ:=(halves (trace (k i) (n i)):ℝ)*Real.log 2-(oddSteps (trace (k i) (n i)):ℝ)*Real.log 3
  have pos (i:ι) (hi:i∈S) : 0<H i:=by
    dsimp [H];rw [primitive_single_exponent (hn i hi) (kp i hi) (ret i hi) (ns i hi) (first i hi)];exact rowCost_pos _
  have total:0<∑i∈S,H i:=Finset.sum_pos pos non
  have cap : 3*(∑i∈S,H i)≤∑z∈S.biUnion Z,(1:ℝ)/z := by
    rw [Finset.sum_biUnion dis,Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi=>logGap_le_recip (hn i hi) (ret i hi) (first i hi))
  have small:=all_newOdd_harmonic_single (S.biUnion Z) (by intro z hz;obtain ⟨i,hi,e⟩:=Finset.mem_biUnion.mp hz
                                                           exact primitive_newOdds (kp i hi) (ret i hi) (ns i hi) z e)
  have hi:(∑i∈S,H i)<Real.log 2:=by linarith only [cap,small,single_log_two]
  dsimp only [H] at total hi
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul] at total hi
  apply firstHalf_character <;> push_cast <;> assumption

private theorem bernoulli_nat (V D g : ℕ) :
    (V+g*D)*V^g≤(V+D)^g*V := by
  induction g with
  | zero => simp
  | succ g ih =>
    have m:=Nat.mul_le_mul_right (V+D) ih
    rw [pow_succ,pow_succ,Nat.succ_mul]
    nlinarith only [m,Nat.zero_le (g*D*D*V^g)]

theorem reduced_single_exponent {A : ℕ} (w : RowReturn A) :
    w.B=firstHalf A ∧ w.g*rowGap A≤3^A := by
  let V:=3^A
  let U:=2^w.B
  have g:V<U:=by
    have p:=pow_gap w.hn w.hk w.ret;rw [w.odd,w.half,pow_mul,pow_mul] at p
    by_contra! bad;exact (not_lt_of_ge (Nat.pow_le_pow_left bad _)) p
  have low:firstHalf A≤w.B:=(Nat.log2_lt (by positivity : 3^A≠0)).mpr g
  have exactb:=primitive_single_exponent w.hn w.hk w.ret w.ns w.first
  rw [w.odd,w.half] at exactb
  have base:2^(firstHalf (A*w.g))≤2*3^(A*w.g) := by
    unfold firstHalf;rw [pow_succ,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by positivity))
  rw [←exactb,pow_mul,pow_mul] at base
  change U^w.g≤2*V^w.g at base
  have id:(V+(U-V))=U:=Nat.add_sub_of_le g.le
  have b:=bernoulli_nat V (U-V) w.g
  rw [id] at b
  have scale:V+w.g*(U-V)≤2*V := by
    apply (Nat.mul_le_mul_right_iff (Nat.pow_pos (show 0<V by positivity))).mp
    nlinarith only [Nat.mul_le_mul_right V base,b]
  have lim:w.g*(U-V)≤V:=by omega
  have small : w.B=firstHalf A := by
    by_contra! no
    have h:=Nat.pow_le_pow_right (by decide : 0<2) (show firstHalf A+1≤w.B by omega)
    rw [pow_succ] at h
    have v:V<2^firstHalf A:=Nat.lt_of_sub_pos (rowGap_pos A)
    have d:U-V≤w.g*(U-V):=Nat.le_mul_of_pos_left _ w.hg
    change 2^firstHalf A*2≤U at h;omega
  refine ⟨small,?_⟩;change w.g*(2^firstHalf A-V)≤V;rw [←small];exact lim
end CollatzLib.CycleShape
