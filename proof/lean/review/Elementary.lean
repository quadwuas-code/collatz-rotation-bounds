import Seat5Conclusion

namespace Seat5

open Collatz CollatzLib.CycleShape CollatzLib.CycleShape.ValuationDistance

/-- The ordinary orbit starts at its odd minimum n > 1 and first returns
after k steps. Among them a are odd steps. A proper cyclic shift by j odd
positions changes exactly five or six entries of the halving-count list. -/
theorem elementary_period {n k a j : ℕ}
    (hn : 1 < n) (odd : n % 2 = 1) (hk : 0 < k)
    (back : iterate k n = n)
    (first : ∀ i, 0 < i → i < k → iterate i n ≠ n)
    (minimum : ∀ i, n ≤ iterate i n)
    (count : a = oddSteps (trace k n))
    (hj : 0 < j) (proper : j < a)
    (mismatch : oddHamming a n (hopIter j n) = 5 ∨
                oddHamming a n (hopIter j n) = 6) :
    a < 20000000 * (3 + 24 * 2 ^ (192 ^ 52 * 80000 ^ 4 * 18 ^ 3)) := by
  let b := halves (trace k n)
  let g := a.gcd b
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (hj.trans proper)
  have factor : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have ns : ¬ Standard n := by unfold Standard; omega
  have red : reducedOdd (trace k n) = a / g := by
    unfold reducedOdd
    rw [← count]
  let w : RowReturn (a / g) :=
    ⟨n, k, b / g, g, Nat.zero_lt_of_lt hn, hk, gp, ns, back, first,
     count.symm.trans factor.symm, (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm, red⟩
  have bound := checked_period w odd minimum j hj
  rw [show a / g * w.g = a from factor] at bound
  have result := bound proper mismatch
  rw [B_eq, exponent] at result
  exact result

-- Check the three recurrences used in the statement.
example (n : ℕ) : step n = if n % 2 = 0 then n / 2 else 3 * n + 1 := rfl

example (k n : ℕ) : oddSteps (trace (k+1) n) =
    oddSteps (trace k (step n)) + (if n % 2 = 0 then 0 else 1) := by
  by_cases h : n % 2 = 0 <;> simp [trace, oddSteps, h]

example (a n m : ℕ) : oddHamming (a+1) n m =
    (if hopExp n = hopExp m then 0 else 1) + oddHamming a (hop n) (hop m) := by
  rw [oddHamming]

#print axioms elementary_period

end Seat5
