import CollatzLib.OddPairPrice
namespace CollatzLib.CycleShape.ValuationDistance
open Collatz RankRate RankCost

private theorem bit_cap {x H:Nat}(u:x+1≤2^H):bits x≤H:=by
  have c:(x:ℝ)+1≤2^H:=by exact_mod_cast u
  have z:=Real.log_le_log (by positivity:0<(x:ℝ)+1) c
  rw [Real.log_pow] at z
  exact (div_le_iff₀ (Real.log_pos (by norm_num:(1:ℝ)<2))).mpr z

/-- True odd-valuation rotation distance, not shortcut-bit distance.
No range bound on the heights or on individual valuations is assumed.
V is the sum of positive discrepancies, not their count. -/
theorem odd_rotation_tradeoff {A:Nat}(w:RowReturn A)(odd:w.n%2=1)(minimum:∀j,w.n ≤ iterate j w.n)
    {k:Nat}(kp:0<k)(ka:k<A*w.g):
    let a:=A*w.g;let y:=hopIter k w.n
    let s:=oddHamming a w.n y;let V:=mass a w.n y
    (alpha-1)*(a:ℝ) ≤ (alpha^(s+1)-1)*(157*((a.log2:ℝ)+1)+633+V):=by
  let a:=A*w.g;let b:=w.B*w.g;let x:=w.n;let y:=hopIter k x
  let s:=oddHamming a x y;let V:=mass a x y;let H:=157*(a.log2+1)+631
  have oa:oddSteps (trace w.k w.n)=a:=w.odd
  obtain ⟨_,ret,_,first⟩:=first_raw_hops odd w.hk w.ret w.first
  rw [oa] at ret first
  have clk:ClockFacts a b x:=(full_facts w odd minimum).1
  have cy:=(lag_height clk.apos w.hn ret clk.time kp ka clk.near)
  change y≤2^(V+1)*x at cy
  have cx:x+1≤2^H:=clk.bits
  have c2:y+1≤2^(H+V+1):=by
    have u:=Nat.mul_le_mul_left (2^(V+1)) cx
    rw [Nat.add_assoc H V 1,pow_add]
    have p:0<(2:Nat)^(V+1):=by positivity
    nlinarith only [u,cy,p]
  have c1:x+1≤2^(H+V+1):=cx.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have per:ShortPeriodic x:=⟨b,clk.apos.trans clk.below,clk.closed⟩
  have yshort:shortIter (hopTime k x) x=y:=(hop_bridge k x odd).1
  have py:ShortPeriodic y:=by
    refine ⟨b,clk.apos.trans clk.below,?_⟩
    rw [←yshort,←(short_add ..).1,Nat.add_comm _ b,(short_add ..).1,clk.closed]
  have oy:y%2=1:=(hop_bridge k x odd).2.2.1
  have sep (t:Nat):hopIter t x≠hopIter t y:=fun eq=>first k kp ka (hop_inj_periodic per py odd oy eq).symm
  have z:=odd_pair_price odd oy sep (bit_cap c1) (bit_cap c2) (le_refl s)
  dsimp only
  change (alpha-1)*(a:ℝ)≤(alpha^(s+1)-1)*(157*((a.log2:ℝ)+1)+633+V)
  have val:((H+V+1:Nat):ℝ)+1=157*((a.log2:ℝ)+1)+633+V:=by dsimp only [H];push_cast;ring
  rw [val] at z;linarith only [z]

/-- s mismatches each of positive size at most E permit no greater
period than the logarithmic term plus s*E, times the exponential s toll. -/
theorem odd_rotation_jump_tradeoff {A:Nat}(w:RowReturn A)(odd:w.n%2=1)(minimum:∀j,w.n ≤ iterate j w.n)
    {k E:Nat}(kp:0<k)(ka:k<A*w.g)
    (jump:∀i,i<A*w.g→hopExp (hopIter i (hopIter k w.n))≤hopExp (hopIter i w.n)+E):
    let a:=A*w.g;let s:=oddHamming a w.n (hopIter k w.n)
    (alpha-1)*(a:ℝ) ≤ (alpha^(s+1)-1)*(157*((a.log2:ℝ)+1)+633+s*E):=by
  let a:=A*w.g;let y:=hopIter k w.n;let s:=oddHamming a w.n y
  have m:(mass a w.n y:ℝ)≤(s:ℝ)*E:=by exact_mod_cast mass_le_count jump
  have z:=odd_rotation_tradeoff w odd minimum kp ka
  dsimp only
  apply z.trans
  exact mul_le_mul_of_nonneg_left (by linarith only [m]) (sub_nonneg.mpr (one_le_pow₀ (by linarith [alpha_laws.1])))
end CollatzLib.CycleShape.ValuationDistance
