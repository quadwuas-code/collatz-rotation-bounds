import CollatzLib.FractionalHamming
import CollatzLib.HalfPartner
import CollatzLib.Rank15Floor
import CollatzLib.HammingGate
namespace CollatzLib.CycleShape.RankCost
open Collatz
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

theorem under_fourteen {a b x k H:Nat}(clk:ClockFacts a b x)(xp:0< x)(kp:0< k)(kb:k<b)
    (low:parityHamming b x (shortIter k x)≤14)(size:(2*3^7*x+1)^41≤2^H):
    41^15*(24*b+(H+40))≤65^15*(H+40):=by
  let y:=shortIter k x
  let d:=parityHamming b x y
  have bp:0<b:=by have z:=clk.below;omega
  have py:shortIter b y=y:=by
    dsimp [y];rw [←(short_add k b x).1,Nat.add_comm k b,(short_add b k x).1,clk.closed]
  have sep (s:Nat):shortIter s x≠shortIter s y:=fun eq=>clk.first k kp kb
    (short_inj_periodic s ⟨b,bp,clk.closed⟩ ⟨b,bp,py⟩ eq).symm
  have near:2^b≤2*3^shortCount b x:=by rw [clk.weight];exact clk.near
  have hp:=half_partner_height xp bp clk.closed kb.le near
  change y ≤ 2*3^(d/2)*x at hp
  change d≤14 at low
  have d7:3^(d/2)≤(3:Nat)^7:=Nat.pow_le_pow_right (by decide) (by omega)
  have yb:y+1≤2*3^7*x+1:=Nat.add_le_add_right (hp.trans (Nat.mul_le_mul_right x (Nat.mul_le_mul_left 2 d7))) 1
  have xb:x+1≤2*3^7*x+1:=by norm_num1;omega
  have r:=fractional_hamming_price (M:=41) (Q:=24) (by decide) (by decide) sep
    ((Nat.pow_le_pow_left xb 41).trans size) ((Nat.pow_le_pow_left yb 41).trans size) low
  convert r using 1 <;> congr 2 <;> omega

private theorem rising_cap (j:Nat)(jb:23≤j):1800*(157*(j+1)+645)<2^j:=by
  induction j,jb using Nat.le_induction with
  | base=>decide
  | succ j hj ih=>
    have old:2^23≤(2:Nat)^j:=Nat.pow_le_pow_right (by decide) hj
    norm_num1 at old;rw [pow_succ (2:Nat) j];omega

private theorem lower_slope {a b:Nat}(clk:3^a<2^b)(ap:0<a):30*a<19*b:=by
  apply (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp
  calc
    2^(30*a)=(2^30)^a:=pow_mul ..
    _ < (3^19)^a:=Nat.pow_lt_pow_left (by decide) ap.ne'
    _ = (3^a)^19:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ < (2^b)^19:=Nat.pow_lt_pow_left clk (by decide)
    _ = 2^(19*b):=by rw [←pow_mul,Nat.mul_comm]

/-- Every proper cyclic rotation of the binary shortcut parity word of a
genuine extra cycle must disagree in at least sixteen places. No assumed
period or maximum, no coprimality of full counts, no phase rank profile. -/
theorem sixteen_word_mismatches {A:Nat}(w:RowReturn A)(odd:w.n%2=1)
    (minimum:∀j,w.n ≤ iterate j w.n){k:Nat}(kp:0< k)(kb:k<w.B*w.g):
    16≤parityHamming (w.B*w.g) w.n (shortIter k w.n):=by
  let a:=A*w.g;let b:=w.B*w.g;let m:=w.n
  let h:=157*(a.log2+1)+631
  obtain ⟨clk,amin⟩:=full_facts w odd minimum
  change ClockFacts a b m at clk
  change 47468≤a at amin
  by_contra! bad
  have even:=cyclic_parityHamming_even clk.closed k
  change parityHamming b m (shortIter k m)<16 at bad
  have low:parityHamming b m (shortIter k m)≤14:=by omega
  have first:(2*3^7*m+1)^41≤2^(41*(h+13)):=by
    have v:=clk.bits
    change m+1≤2^h at v
    have uu:2*3^7*m+1≤2^(h+13):=by rw [pow_add];norm_num1;nlinarith only [Nat.mul_le_mul_left 8192 v]
    rw [Nat.mul_comm 41 _,pow_mul];exact Nat.pow_le_pow_left uu _
  have bill:=under_fourteen clk w.hn kp kb low first
  norm_num1 at bill
  have bound:b≤1800*(h+14):=by omega
  have tiny:a<2^23:=by
    by_contra! large
    have j:23≤a.log2:=(Nat.le_log2 clk.apos.ne').mpr large
    have r:1800*(157*(a.log2+1)+645)<a:=(rising_cap _ j).trans_le (Nat.log2_self_le clk.apos.ne')
    have u:=clk.below;dsimp [h] at bound;omega
  have floor (j:Nat):m≤ hopIter j m:=by rw [←(hop_bridge j m odd).1,←raw_short_exact];exact minimum _
  have m40:=floor40_from_short_row clk odd floor (tiny.trans (by decide))
  have scaled (M H:Nat)(sm:m≤M)(numeric:(2*3^7*M+1)^41≤2^H):
      41^15*(24*b+(H+40))≤65^15*(H+40):=by
    apply under_fourteen clk w.hn kp kb low
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ sm) 1) _).trans numeric
  have cap40:=scaled (2^40) 2136 m40.le (by decide)
  have sl:=lower_slope clk.gap clk.apos
  norm_num1 at cap40
  have len:a<79335:=by omega
  have m15:=floor15_from_short_row clk odd floor len
  have cap15:=scaled 1500000000 1746 m15.le (by decide)
  norm_num1 at cap15;omega
end CollatzLib.CycleShape.RankCost
