import CollatzLib.HammingCycle
import CollatzLib.FactorExclusion
namespace CollatzLib.CycleShape
open Collatz

private theorem parity_sum_even (t x y:ℕ):
    (parityHamming t x y+shortCount t x+shortCount t y)%2=0:=by
  induction t generalizing x y with
  | zero=>rfl
  | succ t ih=>
    have z:=ih (shortStep x) (shortStep y)
    rw [parityHamming,shortCount,shortCount]
    by_cases a:x%2=0 <;> by_cases b:y%2=0 <;> simp [shortOdd,a,b] <;> omega

theorem cyclic_parityHamming_even {B x:ℕ}(ret:shortIter B x=x)(k:ℕ):
    parityHamming B x (shortIter k x)%2=0:=by
  have eq:=congrArg (fun t=>shortCount t x) (Nat.add_comm B k)
  change shortCount (B+k) x=shortCount (k+B) x at eq
  rw [(short_add B k x).2,(short_add k B x).2,ret] at eq
  have ev:=parity_sum_even B x (shortIter k x);omega

private theorem half_floor {B a:ℕ}(ap:0< a)(gap:3^a<2^B):3*a<2*B:=by
  apply (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp
  calc
    2^(3*a)=(2^3)^a:=pow_mul ..
    _ < (3^2)^a:=Nat.pow_lt_pow_left (by decide) ap.ne'
    _ = (3^a)^2:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ < (2^B)^2:=Nat.pow_lt_pow_left gap (by decide)
    _ = 2^(2*B):=by rw [←pow_mul,Nat.mul_comm]

private theorem discharge {B k x h:ℕ}(xp:0< x)(ret:shortIter B x=x)
    (first:∀s,0< s → s< B → shortIter s x≠x)(kp:0< k)(kb:k< B)
    (near:2^B ≤ 2*3^shortCount B x)(bits:x+1 ≤ 2^h)(fit:32*(h+10)< B):
    6 ≤ parityHamming B x (shortIter k x):=by
  let d:=parityHamming B x (shortIter k x)
  by_contra! no
  have even:=cyclic_parityHamming_even ret k
  have small:d ≤ 4:=by dsimp [d];omega
  have t:=cyclic_hamming_price xp ret first kp kb near bits
  change B+(h+2*d+1+1) ≤ (h+2*d+1+1)*2^(d+1) at t
  have up:2^(d+1) ≤ 32:=Nat.pow_le_pow_right (by decide) (show d+1 ≤ 5 by omega)
  have bound:=Nat.mul_le_mul (show h+2*d+1+1 ≤ h+10 by omega) up;omega

/-- All lags, including nonunits: a primitive shortcut cycle at these
odd counts has no proper rotation with four or fewer mismatches.
No log-separation input and no condition on the rotation order. -/
theorem six_shortcut_mismatches_below {B k x:ℕ}(xp:0< x)(ret:shortIter B x=x)
    (first:∀s,0< s → s< B → shortIter s x≠x)(kp:0< k)(kb:k< B)
    (bottom:∀s< B,x ≤ shortIter s x)(gap:3^shortCount B x<2^B)(near:2^B ≤ 2*3^shortCount B x)
    (low:971 ≤ shortCount B x)(hi:shortCount B x<8883004169223466129):
    6 ≤ parityHamming B x (shortIter k x):=by
  let a:=shortCount B x
  have ap:0< a:=by dsimp [a];omega
  have pp:=half_floor ap gap
  by_cases small:a<1636
  · have bits:=bit_gate xp (by decide:0<665) ap ret gap bottom
      (by simpa [a] using small:shortCount B x<665+971) factor_gate_lolow factor_gate_smallupper (by decide)
    exact discharge xp ret first kp kb near bits (by dsimp [a] at *;omega)
  by_cases medium:a<16266
  · have bits:=bit_gate xp (by decide:0<665) ap ret gap bottom
      (by simpa [a] using medium:shortCount B x<665+15601) factor_gate_lolow factor_gate_midupper (by decide)
    exact discharge xp ret first kp kb near bits (by dsimp [a] at *;omega)
  · have bits:=bit_gate xp (by decide:0<4242721909926539673) ap ret gap bottom
      (by simpa [a] using hi:shortCount B x<4242721909926539673+4640282259296926456)
      factor_gate_lower factor_gate_upper (by decide)
    exact discharge xp ret first kp kb near bits (by dsimp [a] at *;omega)
end CollatzLib.CycleShape
