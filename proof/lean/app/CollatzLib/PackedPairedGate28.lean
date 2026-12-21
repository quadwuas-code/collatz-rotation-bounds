import CollatzLib.PackedPairFarey
import CollatzLib.PackedRawFloor28
namespace CollatzLib.CycleShape.Packed
open Collatz
set_option maxHeartbeats 30000000
set_option maxRecDepth 120000
set_option exponentiation.threshold 120000

private theorem loPair28:(2:Nat)^50508≤3^31867:=by decide
private theorem hiPair28:(9*2^28+5:Nat)^15601<2^(2*24727)*(2^28)^15601:=by decide

theorem paired_reduced_count_floor_28 {k n:Nat}(kp:0<k)(np:0<n)(ret:iterate k n=n)
    (ns:¬(n=1∨n=2∨n=4)):
    47468≤rawOddCount k n/(Nat.gcd (rawOddCount k n) (k-rawOddCount k n)):=by
  obtain ⟨B,m,bp,mp,nonstandard,ret_,least,ct,clock⟩:=frozen_to_short_min_clock kp np ret ns
  have floor:2^28≤m:=by
    by_cases lo:m<2^28
    · have raw:=raw_clock B m
      rw [ret_] at raw
      have H:=only_standard_in ordinaryThrough28 mp lo (by omega:0<B+pCount B m) raw
      exact False.elim (nonstandard H)
    · omega
  let a:=rawOddCount k n
  let g:=Nat.gcd a B
  have ap:0<a:=by
    change 0<rawOddCount k n
    rw [←ct]
    exact (true_short_gap bp mp ret_).1
  have gp:0<g:=Nat.gcd_pos_of_pos_left B ap
  obtain ⟨A,eA⟩:=Nat.gcd_dvd_left a B
  obtain ⟨C,eC⟩:=Nat.gcd_dvd_right a B
  have factA:pCount B m=g*A:=ct.trans eA
  have result:=paired_farey_factors mp bp ret_ least floor (by omega:5≤m)
      (by decide:0<31867) loPair28 hiPair28 (by decide:24727*31867=50508*15601+1) gp factA eC
  have BC:k-a=B:=by dsimp only [a];omega
  change 47468≤a/(Nat.gcd a (k-a))
  rw [BC]
  change 47468≤a/g
  rw [eA,Nat.mul_div_cancel_left A gp]
  exact result

theorem paired_total_count_floor_28 {k n:Nat}(kp:0<k)(np:0<n)(ret:iterate k n=n)
    (ns:¬(n=1∨n=2∨n=4)):47468≤rawOddCount k n:=
  Nat.le_trans (paired_reduced_count_floor_28 kp np ret ns) (Nat.div_le_self ..)
end CollatzLib.CycleShape.Packed
