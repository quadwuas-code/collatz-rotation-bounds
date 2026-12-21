import CollatzLib.SixApplyBundle
namespace CollatzLib.CycleShape.FiveRuns.Window
open Collatz RankRate
theorem price_head (p:Panel){u z:Nat}(up:0 < u)(V h:ℝ)(ub:height u ≤ V+h):
    height (feeBundle p u z) ≤ (if z=0 then (jump p:ℝ)+V+h else 2*(V+h)):=by
  by_cases eq:z=0
  · rw [feeBundle,if_pos eq,if_pos eq]
    have tk:1 < (2:Nat)^jump p:=Nat.one_lt_pow (jump_pos p).ne' (by decide)
    have pos:0 < (2^jump p-1)*u:=Nat.mul_pos (by omega) up
    have b:=height_mono pos (Nat.mul_le_mul_right u (Nat.sub_le (2^jump p) 1))
    rw [height_pow2 up] at b;linarith
  · rw [feeBundle,if_neg eq,if_neg eq,height_pow up];norm_num;linarith
theorem weighted_lower (p:Panel){u z:Nat}(up:0 < u)(V h:ℝ)(hl:1 ≤ h)(lb:V ≤ height u):
    (jump p:ℝ)+V-(if z=0 then h else 0) ≤ height (bigTerm p u z).val.natAbs:=by
  rw [big_abs];by_cases eq:z=0
  · rw [if_pos eq,if_pos eq]
    obtain ⟨n,ne⟩:=Nat.exists_eq_succ_of_ne_zero (jump_pos p).ne'
    have lo:2^n ≤ (2:Nat)^(n+1)-1:=by rw [Nat.pow_succ];have q:=Nat.two_pow_pos n;omega
    have pos:0 < (2:Nat)^n*u:=Nat.mul_pos (Nat.two_pow_pos n) up
    have b:=height_mono pos (Nat.mul_le_mul_right u lo)
    rw [height_pow2 up] at b;rw [ne,Nat.cast_succ];linarith only [hl,lb,b]
  · rw [if_neg eq,if_neg eq,height_pow2 up];linarith only [lb]

theorem reflects_price {a V H:Nat}(vp:0 < V)(hp:0 < H){C M:ℝ}
    (cost:height V ≤ C)(mag:M ≤ height H)(cheap:1000*(C-M)+a < 0):
    2^a*V^1000 < H^1000:=by
  apply height_lt_reflect (Nat.pow_pos hp)
  rw [height_pow2 (Nat.pow_pos vp),height_pow vp,height_pow hp];norm_num;linarith only [cost,mag,cheap]

end CollatzLib.CycleShape.FiveRuns.Window
