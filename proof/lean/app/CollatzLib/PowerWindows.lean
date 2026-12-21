import CollatzLib.LanguageExcursion

namespace CollatzLib.CycleShape

/-- Scaled integer enclosure for a power. The exponent e is stored
separately, so every local rounding witness can be tiny even when the
actual powers could not be materialized. -/
structure PowerWindow (X q F e L U:ℕ):Prop where
  lo:L*2^e≤X^q*F
  hi:X^q*F≤U*2^e

theorem window_start (X F:ℕ):PowerWindow X 0 F 0 F F:=by
  constructor <;> simp

theorem window_append {X q F e L U d j l u:ℕ} (f:0<F)
    (prev:PowerWindow X q F e L U)
    (roundL:l*(F*2^j)≤X^d*L^2) (roundU:X^d*U^2≤u*(F*2^j)):
    PowerWindow X (2*q+d) F (2*e+j) l u:=by
  have dl:=Nat.mul_le_mul prev.lo prev.lo
  have du:=Nat.mul_le_mul prev.hi prev.hi
  have dl':L^2*(2^e)^2≤(X^q)^2*F^2:=by nlinarith only [dl]
  have du':(X^q)^2*F^2≤U^2*(2^e)^2:=by nlinarith only [du]
  have lower:= (Nat.mul_le_mul_right ((2^e)^2) roundL).trans (by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (X^d) dl')
  have upper:= (Nat.mul_le_mul_left (X^d) du').trans (by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right ((2^e)^2) roundU)
  constructor
  · apply (Nat.mul_le_mul_left_iff f).mp
    rw [pow_add,pow_add,show 2*q=q*2 by omega,show 2*e=e*2 by omega,pow_mul,pow_mul]
    nlinarith only [lower]
  · apply (Nat.mul_le_mul_left_iff f).mp
    rw [pow_add,pow_add,show 2*q=q*2 by omega,show 2*e=e*2 by omega,pow_mul,pow_mul]
    nlinarith only [upper]

theorem window_ge_power {X q F e L U:ℕ} (f:0<F)
    (v:PowerWindow X q F e L U) (l:F≤L):2^e≤X^q:=by
  apply (Nat.mul_le_mul_right_iff f).mp
  have h:=(Nat.mul_le_mul_right (2^e) l).trans v.lo
  simpa only [Nat.mul_comm F] using h

theorem window_lt_next {X q F e L U:ℕ} (f:0<F)
    (v:PowerWindow X q F e L U) (h:U<2*F):X^q<2^(e+1):=by
  apply (Nat.mul_lt_mul_right f).mp
  have lt:=v.hi.trans_lt (Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _))
  rw [pow_succ]
  nlinarith only [lt]

end CollatzLib.CycleShape

namespace CollatzLib.CycleShape
theorem window_shifted_upper {X q F e L U k b:ℕ} (f:0<F)
    (v:PowerWindow X q F e L U) (h:U<2*F) (xe:3*2^k+1=X) (be:e+1=b+k*q):
    (3*2^k+1)^q<2^b*(2^k)^q:=by
  calc
    _ = X^q:=congrArg (·^q) xe
    _ < 2^(e+1):=window_lt_next f v h
    _ = 2^(b+k*q):=congrArg (2^·) be
    _ = 2^b*(2^k)^q:=by rw [pow_add,pow_mul]
end CollatzLib.CycleShape
