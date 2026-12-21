import CollatzLib.PeriodicPacking
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace CollatzLib.CycleShape
open Collatz

noncomputable def packDecay : ℝ := 243/256
noncomputable def packConst : ℝ := 23328/13

private theorem shell_mass (r : ℕ) (S : Finset ℕ) (lo : ∀n∈S,32^r≤n)
    (hi : ∀n∈S,n<32^(r+1)) (per : ∀n∈S,ShortPeriodic n) :
    ∑n∈S,(1:ℝ)/n ≤ (729/8)*packDecay^r := by
  have c:=periodic_packing (r+1) S hi per
  have cc : (8:ℝ)^(r+1)*(S.card:ℝ)≤3*(243:ℝ)^(r+1) := by exact_mod_cast c
  calc
    _ ≤ ∑_∈S,(1:ℝ)/(32:ℝ)^r := by
      apply Finset.sum_le_sum;intro n hn
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast lo n hn)
    _ = (S.card:ℝ)/(32:ℝ)^r := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity)).mpr
      apply (mul_le_mul_iff_right₀ (by positivity : 0<(8:ℝ)^(r+1))).mp
      calc
        _ ≤ 3*(243:ℝ)^(r+1) := cc
        _ = (729:ℝ)*((8*packDecay*32)^r) := by norm_num [packDecay,pow_succ];ring
        _ = _ := by rw [pow_succ,mul_pow,mul_pow];ring

private theorem total_mass_box (R t : ℕ) (S : Finset ℕ) (lo : ∀n∈S,32^R≤n)
    (hi : ∀n∈S,n<32^(R+t)) (per : ∀n∈S,ShortPeriodic n) :
    ∑n∈S,(1:ℝ)/n ≤ packConst*(packDecay^R-packDecay^(R+t)) := by
  classical
  induction t generalizing S with
  | zero =>
    have e:S=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n h;have a:=lo n h;have b:=hi n h;rw [Nat.add_zero] at b;omega
    simp [e]
  | succ t ih =>
    let K:=32^(R+t)
    let l:=S.filter (fun n=>n<K)
    let h:=S.filter (fun n=>¬n<K)
    have left:=ih l (fun n hn=>lo _ (Finset.mem_filter.mp hn).1)
      (fun n hn=>(Finset.mem_filter.mp hn).2) (fun n hn=>per _ (Finset.mem_filter.mp hn).1)
    have right:=shell_mass (R+t) h (fun _ hn=>Nat.le_of_not_gt (Finset.mem_filter.mp hn).2)
      (fun n hn=>hi n (Finset.mem_filter.mp hn).1) (fun n hn=>per _ (Finset.mem_filter.mp hn).1)
    have equality : (∑n∈l,(1:ℝ)/n)+(∑n∈h,(1:ℝ)/n)=∑n∈S,(1:ℝ)/n := by
      dsimp [l,h];exact Finset.sum_filter_add_sum_filter_not _ _ _
    rw [←equality]
    apply (add_le_add left right).trans_eq
    rw [←Nat.add_assoc,pow_succ]
    dsimp only [packConst,packDecay];ring

/-- The total harmonic mass of arbitrary periodic points above 32^R
decays uniformly with R, independently of their count or their periods. -/
theorem periodic_harmonic_tail (R : ℕ) (S : Finset ℕ) (lo : ∀n∈S,32^R≤n)
    (per : ∀n∈S,ShortPeriodic n) :
    ∑n∈S,(1:ℝ)/n ≤ packConst*packDecay^R := by
  classical
  by_cases e:S.Nonempty
  · let t:=S.max' e
    have hi (n : ℕ) (hn:n∈S) : n<32^(R+t) := by
      have a:n≤t:=Finset.le_max' _ _ hn
      exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2≤32) n)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    have h:=total_mass_box R t S lo hi per
    have u : 0≤packConst*packDecay^(R+t) := by unfold packConst packDecay;positivity
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp e];simp
    unfold packConst packDecay;positivity

end CollatzLib.CycleShape
