import CollatzLib.RotationSwap

namespace CollatzLib.CycleShape

theorem rotate_even_offset (t : List Bool) : offset (t++[false]) = offset t := by
  simp [offset_append,oddSteps]

theorem rotate_odd_offset (t : List Bool) (hg : 3^oddSteps (true::t) ≤ 2^halves t) :
    offset (t++[true]) = 3*offset (true::t)+(2^halves t-3^oddSteps (true::t)) := by
  simp only [offset_append,offset_odd,offset_nil,oddSteps,pow_zero,pow_succ] at *
  omega

/-- At every prime power dividing the gap, integrality at one rotation is
equivalent to integrality at the next. Rotations are not independent tests. -/
theorem rotation_divisor_iff {c : Bool} {t : List Bool} {d : ℕ}
    (hc2 : Nat.Coprime d 2) (hc3 : Nat.Coprime d 3)
    (hg : 3^oddSteps (c::t) < 2^halves (c::t))
    (hd : d ∣ 2^halves (c::t)-3^oddSteps (c::t)) :
    d ∣ offset (c::t) ↔ d ∣ offset (t++[c]) := by
  cases c with
  | false =>
    rw [offset_even, rotate_even_offset]
    exact ⟨hc2.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  | true =>
    have he := rotate_odd_offset t hg.le
    change d ∣ 2^halves t-3^oddSteps (true::t) at hd
    rw [he, Nat.dvd_add_left hd]
    exact ⟨fun h => dvd_mul_of_dvd_right h _, hc3.dvd_of_dvd_mul_left⟩

/-- No fixed cutoff on how long a common prefix must be is implicit: for a
whole cut, both powers in the multiplier are exact. -/
theorem rotation_congruence (p t : List Bool)
    (hg : 3^oddSteps (p++t) ≤ 2^halves (p++t)) :
    2^halves p * offset (t++p) =
      3^oddSteps p * offset (p++t) +
       (2^halves (p++t)-3^oddSteps (p++t))*offset p := by
  rw [halves_append,odd_append,pow_add,pow_add] at hg ⊢
  simp only [offset_append]
  rw [Nat.sub_mul]
  have h := Nat.mul_le_mul_right (offset p) hg
  zify [h]
  ring
end CollatzLib.CycleShape
