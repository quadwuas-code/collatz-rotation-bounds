import CollatzLib.SharpAnchor
namespace CollatzLib.CycleShape
open Collatz

/-- A gap-adaptive cap on period multiplicity, rather than the exponential
uniform worst case. It applies to the whole reduced row. -/
def multCap (A : ℕ) := (2*A*(3^A)^2/(81*(rowGap A)^2)+1)/9
def periodCap (A : ℕ) := 3*(A*multCap A)

theorem row_period_bound {A B n k g : ℕ} (hn : 0<n) (hk : 0<k) (ret : iterate k n=n)
    (ns : ¬Standard n) (first : ∀s,0<s → s<k → iterate s n≠n)
    (oa : oddSteps (trace k n)=A*g) (he : halves (trace k n)=B*g) :
    g≤multCap A ∧ k≤periodCap A := by
  have qa:=(first_return_ray hn hk ret ns first oa he).2
  let V:=3^A
  let D:=2^B-V
  let d:=rowGap A
  have gap : V<2^B := by
    have h:=pow_gap hn hk ret;rw [oa,he,pow_mul,pow_mul] at h
    by_contra! small;exact (not_lt_of_ge (Nat.pow_le_pow_left small g)) h
  have low : firstHalf A≤B := (Nat.log2_lt (show V≠0 by positivity)).mpr gap
  have dl : d≤D := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) low) V
  have pos : 0<81*d^2 := Nat.mul_pos (by decide) (Nat.pow_pos (rowGap_pos A))
  have quo : 9*g-1≤2*A*V^2/(81*d^2) := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    have h1:=Nat.mul_le_mul_left (81*(9*g-1)) (Nat.pow_le_pow_left dl 2)
    change 81*((9*g-1)*D^2+2*D*V)≤2*A*V^2 at qa
    nlinarith only [h1,qa,Nat.zero_le ((2*D)*V)]
  have hgc : g≤multCap A := by
    unfold multCap;apply (Nat.le_div_iff_mul_le (by decide : 0<9)).mpr
    change g*9≤2*A*V^2/(81*d^2)+1
    omega
  have len:=fixed_count_length hn ret;rw [oa] at len
  exact ⟨hgc,len.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hgc))⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem small_row_cuts : ∀ a : Fin 94, anchorCut a.val≤867 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
private theorem prefix_133 : ∀x : Fin 868, x.val%2≠1 ∨
    8*oddSteps (trace 133 x.val)<5*halves (trace 133 x.val) := by decide

/-- All count pairs whose reduced odd component is below 94 are ruled
out at once, regardless of their common multiplier or original size. The
finite computation certifies only short prefix crossings at bounded odd
anchors; it does not assert termination of any unknown orbit. -/
theorem reduced_odd_at_least_94 {A B n k g : ℕ} (hn : 0<n) (hk : 0<k) (ret : iterate k n=n)
    (ns : ¬Standard n) (oa : oddSteps (trace k n)=A*g) (he : halves (trace k n)=B*g) :
    94≤A := by
  by_contra! small
  obtain ⟨s,_,odd,cap,all_⟩:=anchor_crossing_obstruction hn hk ret ns oa he
  let x:=iterate s n
  have sc:=small_row_cuts ⟨A,small⟩
  have xx : x<868 := by change x≤anchorCut A at cap;exact Nat.lt_succ_of_le (cap.trans sc)
  have ex:=(prefix_133 ⟨x,xx⟩).resolve_left (by simpa [x] using odd)
  exact (not_lt_of_ge (all_ 133)) ex
end CollatzLib.CycleShape
