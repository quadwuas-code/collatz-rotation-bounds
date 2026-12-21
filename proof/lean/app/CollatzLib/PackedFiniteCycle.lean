import CollatzLib.PackedRawFloor22
namespace CollatzLib.CycleShape.Packed
open Collatz
private theorem add_raw (s t n:Nat):iterate (s+t) n=iterate t (iterate s n):=by
  induction s generalizing n with
  | zero => simp [iterate]
  | succ s ih=>rw [Nat.succ_add];exact ih (step n)

private theorem period_repeat {k x:Nat}(eq:iterate k x=x)(t:Nat):iterate (t*k) x=x:=by
  induction t with
  | zero=>simp [iterate]
  | succ t ih=>rw [Nat.succ_mul, add_raw, ih,eq]

private theorem standard_after (t x:Nat)(std:x=1∨x=2∨x=4):
    iterate t x=1∨iterate t x=2∨iterate t x=4:=by
  induction t generalizing x with
  | zero=>exact std
  | succ t ih =>
    apply ih (step x)
    rcases std with e|e|e <;> rw [e] <;> decide

/-- Transfer an actual finite basin into a statement about every positive
periodic point in that basin, without bounding its period. -/
theorem only_standard_in {X x k:Nat}(bas:PureRawBasin X)(xp:0<x)(lo:x<X)(kp:0<k)
    (closed:iterate k x=x):x=1∨x=2∨x=4:=by
  obtain ⟨t,one⟩:=bas x xp lo
  have hab:t≤t*k:=Nat.le_mul_of_pos_right t kp
  have rt:=period_repeat closed t
  rw [show t*k=t+(t*k-t) by omega,add_raw,one] at rt
  simpa only [rt] using standard_after (t*k-t) 1 (Or.inl rfl)

theorem cycle_below_4194304 {x k:Nat}(xp:0<x)(lo:x<4194304)(kp:0<k)
    (closed:iterate k x=x):x=1∨x=2∨x=4:=
  only_standard_in ordinaryThrough22 xp lo kp closed
end CollatzLib.CycleShape.Packed
