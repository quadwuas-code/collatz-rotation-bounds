import CollatzLib.CycleBounds
import Mathlib.Data.Nat.Prime.Basic

namespace CollatzLib.CycleShape
open Collatz

theorem odd_append (p t : List Bool) : oddSteps (p++t) = oddSteps p + oddSteps t := by
  induction p with
  | nil => simp [oddSteps]
  | cons b p ih => cases b <;> simp [oddSteps, ih] <;> omega

theorem halves_append (p t : List Bool) : halves (p++t) = halves p + halves t := by
  induction p with
  | nil => simp [halves]
  | cons b p ih => cases b <;> simp [halves, ih] <;> omega

theorem offset_append (p t : List Bool) :
    offset (p++t) = offset p*3^oddSteps t + 2^halves p*offset t := by
  induction p with
  | nil => simp [halves]
  | cons b p ih =>
    cases b <;> simp [halves, odd_append, ih, pow_add, pow_succ] <;> ring

theorem adjacent_swap_offset (p t : List Bool) :
    offset (p++false::true::t) = offset (p++true::false::t) + 2^halves p*3^oddSteps t := by
  simp only [offset_append, oddSteps, offset_even, offset_odd]; ring

theorem gap_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hg : 3^a < 2^b) :
    Nat.Coprime (2^b-3^a) 2 ∧ Nat.Coprime (2^b-3^a) 3 := by
  have add : 2^b-3^a+3^a=2^b := Nat.sub_add_cancel hg.le
  have h2 : 2 ∣ 2^b := by obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'; rw [pow_succ]; exact dvd_mul_left _ _
  have h3 : 3 ∣ 3^a := by obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'; rw [pow_succ]; exact dvd_mul_left _ _
  have h21 : ¬ 2 ∣ 3^a := fun h => (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
  have h31 : ¬ 3 ∣ 2^b := fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  constructor
  · apply Nat.Coprime.symm; rw [Nat.prime_two.coprime_iff_not_dvd]; omega
  · apply Nat.Coprime.symm; rw [Nat.prime_three.coprime_iff_not_dvd]; omega

theorem gap_one_counts {a b : ℕ} (ha : 0 < a) (h : 2^b = 3^a + 1) : a = 1 := by
  have hmod : ∀ i : ℕ, 3^i % 8 = 1 ∨ 3^i % 8 = 3 := by
    intro i; induction i with
    | zero => decide
    | succ i ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with ih|ih <;> rw [ih] <;> decide
  by_contra! hne
  have h3 : 9 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ a by omega)
  have hb : 3 ≤ b := by
    by_contra! hlt
    have hlow := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ 2 by omega)
    omega
  obtain ⟨v,hv⟩ : ∃ v, b = 3+v := ⟨b-3, by omega⟩
  rw [hv,pow_add] at h
  have hz := hmod a
  omega

/-- No two nonstandard integral returning words differ by just one adjacent
exchange of unequal symbols, even if the two starting values differ. -/
theorem no_adjacent_cycles {n k n' k' : ℕ} {p t : List Bool} (hn : 0 < n)
    (hk : 0 < k) (hc : iterate k n = n) (hc' : iterate k' n' = n')
    (hw : trace k n = p++true::false::t)
    (hw' : trace k' n' = p++false::true::t) : Standard n := by
  let a := oddSteps p + (oddSteps t+1)
  let b := halves p + (halves t+1)
  let d := 2^b-3^a
  have ha : oddSteps (trace k n) = a := by simp [hw,odd_append,oddSteps,a]
  have hb : halves (trace k n) = b := by simp [hw,halves_append,halves,b]
  have hA : oddSteps (trace k' n') = a := by simp [hw',odd_append,oddSteps,a]
  have hB : halves (trace k' n') = b := by simp [hw',halves_append,halves,b]
  have hgap := pow_gap hn hk hc
  rw [ha,hb] at hgap
  have hcop := gap_coprime (a := a) (b := b) (by dsimp [a];omega) (by dsimp [b];omega) hgap
  have h := cycle_eq hc
  have h' := cycle_eq hc'
  rw [ha,hb,hw] at h
  rw [hA,hB,hw'] at h'
  have hdiv : d ∣ offset (p++true::false::t) := ⟨n,by dsimp [d];rw [← h];ring⟩
  have hdiv' : d ∣ offset (p++false::true::t) := ⟨n',by dsimp [d];rw [← h'];ring⟩
  rw [adjacent_swap_offset] at hdiv'
  have hd : d ∣ 2^halves p*3^oddSteps t := (Nat.dvd_add_iff_right hdiv).mpr hdiv'
  have hdone : d=1 := ((hcop.1.pow_right _).mul_right (hcop.2.pow_right _)).eq_one_of_dvd hd
  have h1 := gap_one_counts (a := a) (b := b) (by dsimp [a];omega) (by dsimp [d] at hdone;omega)
  exact one_odd hn hk hc (ha.trans h1)

theorem trace_add (i j n : ℕ) :
    trace (i+j) n = trace i n ++ trace j (iterate i n) := by
  induction i generalizing n with
  | zero => simp [trace,iterate]
  | succ i ih => rw [Nat.succ_add]; simp [trace,iterate,ih]

theorem no_adjacent_rotation {n i j : ℕ} {p t : List Bool} (hn : 0 < n)
    (hk : 0 < i+j) (hc : iterate (i+j) n = n) (hw : trace (i+j) n = p++true::false::t)
    (hr : trace j (iterate i n) ++ trace i n = p++false::true::t) : Standard n := by
  have hret : iterate j (iterate i n) = n := by rwa [← iter_add]
  apply no_adjacent_cycles hn hk hc (n' := iterate i n) (k' := j+i) _ hw
  · rwa [trace_add, hret]
  · rw [iter_add, hret]
end CollatzLib.CycleShape
