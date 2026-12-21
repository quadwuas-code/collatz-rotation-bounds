import CollatzLib.CycleShape

namespace CollatzLib.CycleShape
open Collatz

/-- Multiplicative boundbefore closing the path, with denominators cleared. -/
theorem path_bound {m : ℕ} (k n : ℕ) (hm : ∀ i < k, m ≤ iterate i n) :
    2 ^ halves (trace k n) * m ^ oddSteps (trace k n) * iterate k n ≤
      (3*m+1) ^ oddSteps (trace k n) * n := by
  induction k generalizing n with
  | zero => simp [trace, halves, oddSteps, iterate]
  | succ k ih =>
    have hmin : m ≤ n := hm 0 (by omega)
    have htail : ∀ i < k, m ≤ iterate i (step n) :=
      fun i hi => hm (i+1) (by omega)
    have h := ih (step n) htail
    by_cases e : n % 2 = 0
    · simp only [trace, e, ite_true, halves, oddSteps, iterate, pow_succ]
      have he : 2 * step n = n := by simp only [step,e,ite_true]; omega
      calc
        _ = 2*(2 ^ halves (trace k (step n))*m ^ oddSteps (trace k (step n))*iterate k (step n)) := by ring
        _ ≤ 2*((3*m+1) ^ oddSteps (trace k (step n))*step n) := Nat.mul_le_mul_left 2 h
        _ = (3*m+1) ^ oddSteps (trace k (step n)) * (2 * step n) := by ring
        _ = _ := by rw [he]
    · simp only [trace, e, ite_false, halves, oddSteps, iterate, pow_succ]
      have ho : m * step n ≤ (3*m+1)*n := by simp [step, e]; nlinarith
      calc
        _ = m*(2 ^ halves (trace k (step n))*m ^ oddSteps (trace k (step n))*iterate k (step n)) := by ring
        _ ≤ m*((3*m+1) ^ oddSteps (trace k (step n))*step n) := Nat.mul_le_mul_left m h
        _ = (3*m+1) ^ oddSteps (trace k (step n))*(m*step n) := by ring
        _ ≤ (3*m+1) ^ oddSteps (trace k (step n))*((3*m+1)*n) := Nat.mul_le_mul_left _ ho
        _ = _ := by ring

theorem minimum_bound {m k n : ℕ} (hn : 0 < n) (hc : iterate k n = n)
    (hm : ∀ i < k, m ≤ iterate i n) :
    2 ^ halves (trace k n) * m ^ oddSteps (trace k n) ≤
      (3*m+1) ^ oddSteps (trace k n) := by
  have h := path_bound k n hm
  rw [hc] at h
  exact (Nat.mul_le_mul_right_iff hn).mp h

abbrev Standard (n : ℕ) : Prop := n = 1 ∨ n = 2 ∨ n = 4

theorem standard_step {n : ℕ} (h : Standard n) : Standard (step n) := by
  rcases h with rfl | rfl | rfl <;> decide

theorem standard_iter (k : ℕ) {n : ℕ} (h : Standard n) : Standard (iterate k n) := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih => exact ih (standard_step h)

theorem iter_add (i j n : ℕ) : iterate (i+j) n = iterate j (iterate i n) := by
  induction i generalizing n with
  | zero => simp [iterate]
  | succ i ih => rw [Nat.succ_add]; exact ih (step n)

theorem iter_pos (k : ℕ) {n : ℕ} (h : 0 < n) : 0 < iterate k n := by
  induction k generalizing n with
  | zero => exact h
  | succ k ih =>
    apply ih
    unfold step; split <;> omega

theorem standard_if_hit {n k i : ℕ} (hc : iterate k n = n) (hi : i ≤ k)
    (hs : Standard (iterate i n)) : Standard n := by
  have h := standard_iter (k-i) hs
  rwa [← iter_add, Nat.add_sub_of_le hi, hc] at h

theorem min_three_nonstandard {n k : ℕ} (hn : 0 < n) (hc : iterate k n = n)
    (hs : ¬ Standard n) : ∀ i < k, 3 ≤ iterate i n := by
  intro i hi
  have hp := iter_pos i hn
  have hx : ¬ Standard (iterate i n) := fun h => hs (standard_if_hit hc hi.le h)
  unfold Standard at hx; omega

theorem excluded_by_gap {n k b : ℕ} (hn : 0 < n) (hk : 0 < k) (hc : iterate k n = n)
    (hlow : 2^b ≤ 3^oddSteps (trace k n))
    (hhigh : 10^oddSteps (trace k n) < 2^(b+1)*3^oddSteps (trace k n)) :
    Standard n := by
  by_contra hs
  have hbound := minimum_bound hn hc (min_three_nonstandard hn hc hs)
  have hgap := pow_gap hn hk hc
  have hb : b < halves (trace k n) := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ halves (trace k n) by omega)
  have hle' := Nat.mul_le_mul_right (3^oddSteps (trace k n)) hle
  change _ ≤ 10^oddSteps (trace k n) at hbound
  omega

theorem one_odd {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hc : iterate k n = n)
    (ha : oddSteps (trace k n) = 1) : Standard n :=
  excluded_by_gap (b := 1) hn hk hc (by rw [ha]; decide) (by rw [ha]; decide)

theorem two_odd {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hc : iterate k n = n)
    (ha : oddSteps (trace k n) = 2) : Standard n :=
  excluded_by_gap (b := 3) hn hk hc (by rw [ha]; decide) (by rw [ha]; decide)

theorem iterate_mul_period {k n : ℕ} (hc : iterate k n = n) (d : ℕ) : iterate (d*k) n = n := by
  induction d with
  | zero => simp [iterate]
  | succ d ih => rw [Nat.succ_mul, iter_add, ih, hc]

theorem standard_of_eventual {k n d : ℕ} (hk : 0 < k) (hc : iterate k n = n)
    (hd : Standard (iterate d n)) : Standard n := by
  apply standard_if_hit (iterate_mul_period hc d) _ hd
  exact Nat.le_mul_of_pos_right d hk

theorem minimum_of_verified_basin {m n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hc : iterate k n = n) (hs : ¬ Standard n)
    (hbasin : ∀ v, 0 < v → v < m → ∃ d, Standard (iterate d v)) :
    ∀ i < k, m ≤ iterate i n := by
  intro i _
  by_contra! h
  obtain ⟨d,hd⟩ := hbasin (iterate i n) (iter_pos i hn) h
  apply hs
  apply standard_of_eventual hk hc (d := i+d)
  rwa [iter_add]

theorem excluded_by_min_gap {n k b m : ℕ} (hn : 0 < n) (hk : 0 < k) (hc : iterate k n = n)
    (hbasin : ∀ v, 0 < v → v < m → ∃ d, Standard (iterate d v))
    (hlow : 2^b ≤ 3^oddSteps (trace k n))
    (hhigh : (3*m+1)^oddSteps (trace k n) < 2^(b+1)*m^oddSteps (trace k n)) :
    Standard n := by
  by_contra hs
  have hbound := minimum_bound hn hc (minimum_of_verified_basin hn hk hc hs hbasin)
  have hgap := pow_gap hn hk hc
  have hb : b < halves (trace k n) := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ halves (trace k n) by omega)
  have hle' := Nat.mul_le_mul_right (m^oddSteps (trace k n)) hle
  omega

theorem six_basin (v : ℕ) (hp : 0 < v) (hh : v < 6) : ∃ d, Standard (iterate d v) := by
  use 8
  interval_cases v <;> decide

theorem three_odd {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hc : iterate k n = n)
    (ha : oddSteps (trace k n) = 3) : Standard n :=
  excluded_by_min_gap (b := 4) hn hk hc six_basin (by rw [ha]; decide) (by rw [ha]; decide)

theorem four_odd {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hc : iterate k n = n)
    (ha : oddSteps (trace k n) = 4) : Standard n :=
  excluded_by_min_gap (b := 6) hn hk hc six_basin (by rw [ha]; decide) (by rw [ha]; decide)
/-- Each term's power of two is at most that of the entire trace. Summing the
remaining geometric series gives the inequality, without natural subtraction. -/
theorem offset_envelope (t : List Bool) :
    2*offset t + 2^halves t ≤ 2^halves t * 3^oddSteps t := by
  induction t with
  | nil => simp [halves, oddSteps]
  | cons d t ih =>
    cases d with
    | false =>
      simp only [halves, oddSteps, offset_even, pow_succ]
      nlinarith
    | true =>
      simp only [halves, oddSteps, offset_odd, pow_succ]
      have hp : 1 ≤ 2^halves t := Nat.one_le_pow _ _ (by decide)
      have hh := Nat.mul_le_mul_right (3^oddSteps t) hp
      nlinarith

/-- Uniform cutoff on every member, not just the minimum, with a fixed odd
count. Thus checking that count needs no empirical cutoff on starting values. -/
theorem fixed_count_size {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hc : iterate k n = n) :
    2*n+1 ≤ (3^oddSteps (trace k n))^2 := by
  let u := 3^oddSteps (trace k n)
  let v := 2^halves (trace k n)
  let d := v-u
  have hg : u < v := pow_gap hn hk hc
  have hd : 0 < d := by dsimp [d]; omega
  have hv : v = d+u := by dsimp [d]; omega
  have he : n*d = offset (trace k n) := cycle_eq hc
  have hb : 2*offset (trace k n) + v ≤ v*u := offset_envelope _
  rw [← he, hv] at hb
  change 2*n+1 ≤ u^2
  have hu : 1 ≤ u := Nat.one_le_pow _ _ (by decide)
  have hpos : 0 ≤ u*(u-1) := Nat.zero_le _
  have hsub : u-1+1 = u := by omega
  have hsmall : u*(u-1) ≤ d*(u*(u-1)) := Nat.le_mul_of_pos_left _ hd
  apply (Nat.mul_le_mul_left_iff hd).mp
  nlinarith [show u*(u-1)+u = u^2 by nlinarith [congrArg (fun x => u*x) hsub]]

theorem fixed_count_length {n k : ℕ} (hn : 0 < n) (hc : iterate k n = n) :
    k ≤ 3 * oddSteps (trace k n) := by
  have hb := minimum_bound hn hc (m := 1) (fun i _ => iter_pos i hn)
  simp only [one_pow, mul_one] at hb
  change 2 ^ halves (trace k n) ≤ 4 ^ oddSteps (trace k n) at hb
  rw [show 4 = 2^2 by decide, ← pow_mul] at hb
  have hle : halves (trace k n) ≤ 2*oddSteps (trace k n) := by
    by_contra! h
    exact (not_lt_of_ge hb) (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  have hl := count_length k n
  omega
/-- A natural-number difference-of-powers upper bound. No logarithms or estimates
on the spacing of powers of 2 and 3 are needed. -/
theorem pow_inc (x a : ℕ) :
    (x+1)^(a+1) ≤ x^(a+1) + (a+1)*(x+1)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    calc
      _ = x*(x+1)^(a+1)+(x+1)^(a+1) := by ring
      _ ≤ x*(x^(a+1)+(a+1)*(x+1)^a)+(x+1)^(a+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ ≤ x^(a+1+1)+(a+1+1)*(x+1)^(a+1) := by
        have h : 0 ≤ (a+1)*(x+1)^a := Nat.zero_le _
        ring_nf at *; omega

/-- Absolute upper bound on a cycle's least element in terms of its odd count,
with the exact integer power gap retained as a multiplier. -/
theorem minimum_gap_bound {m n k z : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hk : 0 < k) (hc : iterate k n = n) (hlow : ∀ i < k, m ≤ iterate i n)
    (ha : oddSteps (trace k n) = z+1) :
    (2^halves (trace k n) - 3^(z+1))*m ≤ (z+1)*4^z := by
  have hi := minimum_bound hn hc hlow
  have hg := pow_gap hn hk hc
  rw [ha] at hi hg
  have h1 := pow_inc (3*m) z
  have h2 : (3*m+1)^z ≤ (4*m)^z := Nat.pow_le_pow_left (by omega) z
  have h3 := Nat.mul_le_mul_left (z+1) h2
  simp only [mul_pow] at h1 h3
  have h4 : (2^halves (trace k n) - 3^(z+1))*m^(z+1) ≤ (z+1)*(4^z*m^z) := by
    rw [Nat.sub_mul]
    omega
  rw [pow_succ m z] at h4
  apply (Nat.mul_le_mul_right_iff (pow_pos hm z)).mp
  calc
    _ = (2^halves (trace k n) - 3^(z+1))*(m^z*m) := by ring
    _ ≤ _ := h4
    _ = _ := by ring

theorem one_odd_period {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hc : iterate k n = n)
    (ha : oddSteps (trace k n) = 1) : Standard n ∧ k = 3 := by
  refine ⟨one_odd hn hk hc ha, ?_⟩
  have hl := fixed_count_length hn hc
  have he := pow_gap hn hk hc
  have hcount := count_length k n
  rw [ha] at hl he hcount
  have hge : 2 ≤ halves (trace k n) := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show halves (trace k n) ≤ 1 by omega)
    norm_num at he hle
    omega
  omega

theorem two_odd_period {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hc : iterate k n = n)
    (ha : oddSteps (trace k n) = 2) : Standard n ∧ k = 6 := by
  refine ⟨two_odd hn hk hc ha, ?_⟩
  have hl := fixed_count_length hn hc
  have he := pow_gap hn hk hc
  have hcount := count_length k n
  rw [ha] at hl he hcount
  have hge : 4 ≤ halves (trace k n) := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show halves (trace k n) ≤ 3 by omega)
    norm_num at he hle
    omega
  omega

end CollatzLib.CycleShape
