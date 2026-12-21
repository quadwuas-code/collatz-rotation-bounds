import CollatzTargets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases


namespace CollatzLib.CycleShape
open Collatz

/-- `true` stands for a full 3n+1 step; `false` for a halving. -/
def trace : ℕ → ℕ → List Bool
  | 0, _ => []
  | k+1, n => (if n % 2 = 0 then false else true) :: trace k (step n)

def oddSteps : List Bool → ℕ
  | [] => 0
  | true :: t => oddSteps t + 1
  | false :: t => oddSteps t

def halves : List Bool → ℕ
  | [] => 0
  | true :: t => halves t
  | false :: t => halves t + 1

/-- A pair (i,j) for each odd step: i later odd steps and j earlier halves. -/
def terms : List Bool → List (ℕ × ℕ)
  | [] => []
  | true :: t => (oddSteps t, 0) :: terms t
  | false :: t => (terms t).map fun (i,j) => (i,j+1)

def weight (p : ℕ × ℕ) : ℕ := 3 ^ p.1 * 2 ^ p.2
def offset (t : List Bool) : ℕ := ((terms t).map weight).sum

@[simp] theorem offset_nil : offset [] = 0 := rfl
@[simp] theorem offset_odd (t : List Bool) :
    offset (true :: t) = 3 ^ oddSteps t + offset t := by simp [offset, terms, weight]
@[simp] theorem offset_even (t : List Bool) :
    offset (false :: t) = 2 * offset t := by
  unfold offset
  simp only [terms, List.map_map]
  generalize terms t = l
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨i,j⟩ := p
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, weight, pow_succ] at *
    rw [ih]
    ring

theorem affine (k n : ℕ) :
    2 ^ halves (trace k n) * iterate k n =
      3 ^ oddSteps (trace k n) * n + offset (trace k n) := by
  induction k generalizing n with
  | zero => simp [trace, halves, oddSteps, iterate]
  | succ k ih =>
    specialize ih (step n)
    by_cases e : n % 2 = 0
    · simp only [trace, e, ite_true, halves, oddSteps, iterate, offset_even, pow_succ]
      have hh : 2 * step n = n := by simp only [step,e,ite_true]; omega
      calc
        _ = 2 * (2 ^ halves (trace k (step n)) * iterate k (step n)) := by ring
        _ = 3 ^ oddSteps (trace k (step n)) * (2 * step n) + 2 * offset (trace k (step n)) := by rw [ih]; ring
        _ = _ := by rw [hh]
    · simp only [trace, e, ite_false, halves, oddSteps, iterate, offset_odd, pow_succ]
      conv_lhs => rw [ih]
      have hh : step n = 3*n+1 := by simp [step, e]
      rw [show 3 ^ oddSteps (trace k (step n)) * step n =
         3 ^ oddSteps (trace k (step n)) * (3*n+1) from congrArg _ hh]
      ring

theorem offset_pos_iff (t : List Bool) : 0 < offset t ↔ 0 < oddSteps t := by
  induction t with
  | nil => simp [oddSteps]
  | cons b t ih =>
    cases b with
    | false => simp [oddSteps, ih]
    | true => simp only [offset_odd, oddSteps]; constructor <;> intro h <;> positivity

theorem count_length (k n : ℕ) : oddSteps (trace k n) + halves (trace k n) = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    specialize ih (step n)
    by_cases e : n % 2 = 0 <;> simp [trace, e, halves, oddSteps] <;> omega

theorem cycle_has_odd {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hc : iterate k n = n) :
    0 < oddSteps (trace k n) := by
  by_contra! h
  have ha : oddSteps (trace k n) = 0 := by omega
  have hzero : offset (trace k n) = 0 := by
    have := (offset_pos_iff (trace k n)).1; omega
  have eq := affine k n
  rw [hc, ha, hzero] at eq
  simp only [pow_zero, one_mul, add_zero] at eq
  have hlen := count_length k n
  have he : 0 < halves (trace k n) := by omega
  have hp : 1 < 2 ^ halves (trace k n) := Nat.one_lt_two_pow_iff.mpr he.ne'
  nlinarith [Nat.mul_le_mul_right n (show 2 ≤ 2 ^ halves (trace k n) by omega)]

theorem cycle_eq {n k : ℕ} (hc : iterate k n = n) :
    n * (2 ^ halves (trace k n) - 3 ^ oddSteps (trace k n)) = offset (trace k n) := by
  have eq := affine k n
  rw [hc] at eq
  rw [Nat.mul_sub, mul_comm n, mul_comm n]; omega

theorem pow_gap {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hc : iterate k n = n) :
    3 ^ oddSteps (trace k n) < 2 ^ halves (trace k n) := by
  have hpos := (offset_pos_iff _).2 (cycle_has_odd hn hk hc)
  have eq := cycle_eq hc
  by_contra! h
  rw [Nat.sub_eq_zero_of_le h, mul_zero] at eq
  omega

end CollatzLib.CycleShape
