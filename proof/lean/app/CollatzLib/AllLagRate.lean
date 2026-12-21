import CollatzLib.ExactHammingRate
namespace CollatzLib.CycleShape.RankRate
open Collatz CollatzLib.CycleShape.RankCost
private theorem bit_floor {x h:Nat}(up:x+1≤2^h):bits x≤h:=by
  have c:(x:ℝ)+1≤2^h:=by exact_mod_cast up
  have u:=Real.log_le_log (by positivity:(0:ℝ)<x+1) c
  rw [Real.log_pow] at u
  exact (div_le_iff₀ (Real.log_pos (by norm_num:(1:ℝ)<2))).mpr u

/-- Logarithmic growth at the exact exponential base for *every* shift,
including shifts of bounded order. Inputs are only the genuine primitive
row, minimum, and a proper lag; 'd' is the actual mismatch count. -/
theorem all_lag_rate {A:Nat}(w:RowReturn A)(odd:w.n%2=1)
    (minimum:∀j,w.n ≤ iterate j w.n){k:Nat}(kp:0< k)(kb:k<w.B*w.g):
    let b:=w.B*w.g;let d:=parityHamming b w.n (shortIter k w.n)
    (alpha-1)*(b:ℝ) ≤ (160*((b.log2:ℝ)+1)+640)*alpha^(d+1):=by
  let a:=A*w.g;let b:=w.B*w.g;let x:=w.n;let y:=shortIter k x
  let d:=parityHamming b x y;let J:=b.log2;let h:=157*(a.log2+1)+631
  dsimp only
  change (alpha-1)*(b:ℝ)≤(160*((J:ℝ)+1)+640)*alpha^(d+1)
  obtain ⟨clk,_⟩:=full_facts w odd minimum;change ClockFacts a b x at clk
  have bp:0<b:=clk.apos.trans clk.below
  have j:a.log2≤J:=(Nat.le_log2 bp.ne').mpr ((Nat.log2_self_le clk.apos.ne').trans clk.below.le)
  have al:=alpha_laws
  have pp:0<alpha:=by linarith [al.1]
  have g:0<alpha-1:=by linarith [al.1]
  have pw:0<alpha^(d+1):=pow_pos pp _
  by_cases sm:d≤2*J
  · have py:shortIter b y=y:=by
      dsimp only [y];rw [←(short_add k b x).1,Nat.add_comm k b,(short_add b k x).1,clk.closed]
    have sep (t:Nat):shortIter t x≠shortIter t y:=fun z=>clk.first k kp kb
      (short_inj_periodic t ⟨b,bp,clk.closed⟩ ⟨b,bp,py⟩ z).symm
    have near:2^b≤2*3^shortCount b x:=by rw [clk.weight];exact clk.near
    have cap:=half_partner_height w.hn bp clk.closed kb.le near
    change y≤2*3^(d/2)*x at cap
    have e:(3:Nat)^(d/2)≤2^d:=by
      calc
        _≤4^(d/2):=Nat.pow_le_pow_left (by decide) _
        _=2^(2*(d/2)):=by rw [pow_mul (2:Nat) 2 _];rfl
        _≤_:=Nat.pow_le_pow_right (by decide) (by omega)
    have c: x+1≤2^h:=clk.bits
    have cy:y+1≤2^(h+d+1):=by
      have scaled:=Nat.mul_le_mul e c
      have one:=Nat.two_pow_pos d
      rw [pow_succ,pow_add];nlinarith only [cap,scaled,Nat.pow_pos (by decide:0<3) (n:=d/2)]
    have cx:x+1≤2^(h+d+1):=c.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have use:=sharp_pair_price sep (bit_floor cx) (bit_floor cy) (le_refl d)
    have cost:h+d+1+1≤160*(J+1)+640:=by dsimp only [h];omega
    have cr:((h+d+1:Nat):ℝ)+1≤160*((J:ℝ)+1)+640:=by exact_mod_cast cost
    have z:=mul_le_mul_of_nonneg_left cr pw.le
    nlinarith only [use,z,Nat.cast_nonneg (α:=ℝ) (h+d+1)]
  · have eh:2*(J+1)≤d+1:=by omega
    have hr:(2:ℝ)^(J+1) ≤ alpha^(d+1):=calc
      _ ≤ (alpha^2)^(J+1):=pow_le_pow_left₀ (by norm_num) (by nlinarith [al.1,mul_self_nonneg (alpha-3/2)]) _
      _ = alpha^(2*(J+1)):= (pow_mul ..).symm
      _ ≤ _:=pow_le_pow_right₀ (by linarith [al.1]) eh
    have bb:(b:ℝ)<(2:ℝ)^(J+1):=by exact_mod_cast (Nat.lt_log2_self (n:=b))
    have c:1≤160*((J:ℝ)+1)+640:=by have :=Nat.cast_nonneg (α:=ℝ) J;linarith
    have u:=mul_le_mul_of_nonneg_right c pw.le
    have v:=mul_le_mul_of_nonneg_right (show alpha-1≤1 by linarith [al.2]) (Nat.cast_nonneg (α:=ℝ) b)
    linarith only [u,v,bb,hr]
end CollatzLib.CycleShape.RankRate
