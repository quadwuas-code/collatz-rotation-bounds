import CollatzLib.CycleLogGap
namespace CollatzLib.CycleShape
open Collatz

/-- An absolute, gap-linear row cap, useful when the row sits exceptionally
close to log₂(3). It is independent of A apart from the one reduced power
ratio. Take the minimum with the previously proved quadratic bound. -/
def linearMultCap (A : ℕ) := 1200*3^A / rowGap A

theorem linear_row_period {A B g n k : ℕ}
    (hn : 0<n) (hk : 0<k) (ret : iterate k n=n)
    (first : ∀s,0<s → s<k → iterate s n≠n)
    (oa : oddSteps (trace k n)=A*g) (he : halves (trace k n)=B*g) :
    g≤linearMultCap A ∧ k≤3*(A*linearMultCap A) := by
  let V:=3^A
  let U:=2^B
  let d:=rowGap A
  let D:=U-V
  have gap : V<U := by
    have p:=pow_gap hn hk ret;rw [oa,he,pow_mul,pow_mul] at p
    by_contra! le;exact (not_lt_of_ge (Nat.pow_le_pow_left le g)) p
  have lower : firstHalf A≤B := (Nat.log2_lt (show V≠0 by positivity)).mpr gap
  have dD : d≤D := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) lower) V
  have dV : d≤V := by
    have q:=Nat.log2_self_le (show V≠0 by positivity)
    change 2^(V.log2+1)-V≤V;rw [pow_succ];omega
  have rp:=linear_multiplier_tail (R:=0) hn hk ret first (fun i _=>iter_pos i hn) oa he
  have castD : (D:ℝ)=(2:ℝ)^B-(3:ℝ)^A := by change ((U-V:ℕ):ℝ)=_;rw [Nat.cast_sub gap.le];norm_num [U,V]
  have castU : (U:ℝ)=(2:ℝ)^B := by norm_num [U]
  rw [←castD,←castU] at rp
  simp only [packConst,pow_zero,mul_one] at rp
  have tightR : (13:ℝ)*g*D≤7776*U := by linarith
  have tight : 13*g*D≤7776*U := by exact_mod_cast tightR
  have ueq : V+D=U:=Nat.add_sub_of_le gap.le
  have dscaled : d*U≤D*(V+d) := by rw [←ueq];nlinarith only [Nat.mul_le_mul_right V dD]
  have q:=Nat.mul_le_mul_left (13*g) dscaled
  have z:=Nat.mul_le_mul_right (V+d) tight
  have cut : 13*g*d≤7776*(V+d) := by
    apply (Nat.mul_le_mul_right_iff (lt_of_le_of_lt (Nat.zero_le _) gap)).mp
    nlinarith only [q,z]
  have final : g*d≤1200*V := by nlinarith only [cut,dV,Nat.zero_le V]
  have gc : g≤linearMultCap A := (Nat.le_div_iff_mul_le (rowGap_pos A)).mpr final
  have t:=fixed_count_length hn ret;rw [oa] at t
  exact ⟨gc,t.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ gc))⟩

end CollatzLib.CycleShape
