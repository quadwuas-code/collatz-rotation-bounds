import CollatzLib.RankJumpPacking
namespace CollatzLib.CycleShape.RankCost
open Collatz
private theorem one_tick {A B x:Nat}(ap:0< A)(ab:B≤2*A)(odd:x%2=1)(i:Nat):
    chrono A B x (i+1) ≤ chrono A B x i+1:=by
  have exp:=hopExp_pos (hop_bridge i x odd).2.2.1
  have ht:= (hop_chain i 1 x).2
  change hopTime (i+1) x=hopTime i x+(hopExp (hopIter i x)+0) at ht
  have num:B*(i+1)≤B*i+A*2:=by rw [Nat.mul_succ,Nat.mul_comm A 2];omega
  have kle:=Nat.div_le_div_right (c:=A) num
  rw [Nat.add_mul_div_left _ _ ap] at kle
  unfold chrono;omega

theorem profile_walk {A B x t h:Nat}(ap:0< A)(ab:B≤2*A)(odd:x%2=1)
    (ret:shortIter B x=x)(time:hopTime A x=B)(unit:B*t=A*h+1):
    ForwardBound A B (profile A B x t):=by
  intro r
  let i:=t*r%A
  have b:hopIter A x=x:=by rw [←(hop_bridge A x odd).1,time,ret]
  have base:B*i%A=r%A:=by
    dsimp only [i];rw [Nat.mul_mod_mod,←Nat.mul_assoc,unit,Nat.add_mul,one_mul,Nat.mul_assoc,Nat.mul_add_mod_self_left]
  have next:B*(i+1)%A=(r+B)%A:=by
    rw [Nat.mul_succ,←Nat.mod_add_mod,base,Nat.mod_add_mod]
  rw [←base,←next,profile_eq ap b time unit,profile_eq ap b time unit]
  exact one_tick ap ab odd i

theorem stride_hamming {A B x t h q:Nat}(ap:0< A)(ab:B≤2*A)(odd:x%2=1)
    (ret:shortIter B x=x)(time:hopTime A x=B)(unit:B*t=A*h+1)
    (dp:0< q*B%A)(few:(rises A (profile A B x t)).card<A/(q*B%A)):
    parityHamming B x (shortIter h x) ≤
      2*(1+(rises A (profile A B x t)).card*(A/(q*B%A)*q+1)):=by
  apply rank_rise_hamming ap odd ret time unit
  exact jump_packing ap (profile_walk ap ab odd ret time unit) dp few
end CollatzLib.CycleShape.RankCost
