import CollatzLib.HammingClockBridge
import CollatzLib.DyadicLiftOrder
namespace CollatzLib.CycleShape.RankCost
open Collatz

noncomputable def chrono (A B x i:Nat):Int:=(B*i/A:Nat)- (hopTime i x:Int)
noncomputable def profile (A B x t r:Nat):Int:=chrono A B x (t*r%A)

theorem chrono_mod {A B x:Nat}(ap:0< A)(back:hopIter A x=x)(time:hopTime A x=B)(i:Nat):
    chrono A B x (i%A)=chrono A B x i:=by
  let q:=i/A;let r:=i%A
  have decomp:q*A+r=i:=Nat.div_add_mod' i A
  have p:=hop_mult_counts back q
  have clk:hopTime i x=q*B+hopTime r x:=by conv_lhs=>rw [←decomp,(hop_chain ..).2,p.1,p.2,time]
  have num:B*i=B*r+A*(q*B):=by calc
    _=B*(q*A+r):=congrArg (B*·) decomp.symm
    _=_:=by ring
  have quo:B*i/A=B*r/A+q*B:=by rw [num,Nat.add_mul_div_left _ _ ap]
  unfold chrono;change (B*r/A:Nat)-(hopTime r x:Int)=(B*i/A:Nat)-(hopTime i x:Int)
  rw [clk,quo];push_cast;ring

private theorem inverse_rank {A B t h:Nat}(unit:B*t=A*h+1)(i:Nat):t*(B*i%A)%A=i%A:=by
  rw [Nat.mul_mod_mod,show t*(B*i)=(B*t)*i by ring,unit,Nat.add_mul,one_mul,Nat.mul_assoc,Nat.mul_add_mod_self_left]

theorem profile_eq {A B x t h:Nat}(ap:0< A)(back:hopIter A x=x)(time:hopTime A x=B)
    (unit:B*t=A*h+1)(i:Nat):profile A B x t (B*i%A)=chrono A B x i:=by
  rw [profile,inverse_rank unit,chrono_mod ap back time]

def changes (A:Nat)(d:Nat→Int):Finset Nat:=(Finset.range A).filter (fun r=>d ((r+1)%A)≠d r)

/-- The physical shortcut parity word differs from its nontrivial unit-rank shift in
at most twice one plus the number of actual jumps of the cyclic rank-clock defect. -/
theorem rank_word_bridge {A B x t h:Nat}(ap:0< A)(odd:x%2=1)(ret:shortIter B x=x)
    (time:hopTime A x=B)(unit:B*t=A*h+1):
    parityHamming B x (shortIter h x)≤2*(1+(changes A (profile A B x t)).card):=by
  classical
  let d:=profile A B x t
  let R:=fun i=>B*i%A
  let E:=(Finset.range A).filter (fun i=>hopTime (i+t) x≠hopTime i x+h)
  have back:hopIter A x=x:=by rw [←(hop_bridge A x odd).1,time,ret]
  have pr(i:Nat):d (R i)=chrono A B x i:=profile_eq ap back time unit i
  have neq(i:Nat):B*(i+t)=R i+1+A*(B*i/A+h):=by
    have decomp:=Nat.mod_add_div (B*i) A
    dsimp only [R];rw [Nat.mul_add,unit]
    nlinarith only [decomp]
  have rshift (i:Nat):R (i+t)=(R i+1)%A:=by dsimp only [R] at *;rw [neq,Nat.add_mul_mod_self_left]
  have inj:Set.InjOn R (↑E:Set Nat):=by
    intro i hi j hj ee
    have ev:=congrArg (fun r=>t*r%A) ee
    change t*(B*i%A)%A=t*(B*j%A)%A at ev
    rw [inverse_rank unit,inverse_rank unit,Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hi).1),
      Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)] at ev
    exact ev
  have bad:E.image R⊆insert (A-1) (changes A d):=by
    intro r mem
    obtain ⟨i,ei,rfl⟩:=Finset.mem_image.mp mem
    by_cases hit:R i=A-1
    · simp [hit]
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_filter.mpr
      have rl:R i< A:=Nat.mod_lt _ ap
      refine ⟨Finset.mem_range.mpr rl,?_⟩
      intro equiv
      rw [←rshift,pr,pr] at equiv
      have quo:B*(i+t)/A=B*i/A+h:=by rw [neq,Nat.add_mul_div_left _ _ ap,Nat.div_eq_of_lt (by omega),Nat.zero_add]
      unfold chrono at equiv
      rw [quo] at equiv;push_cast at equiv
      exact (Finset.mem_filter.mp ei).2 (by omega)
  have cb:=Finset.card_le_card bad
  rw [Finset.card_image_of_injOn inj] at cb
  have ins:=Finset.card_insert_le (A-1) (changes A d)
  have hb:=hamming_clock_bridge odd ret time t h
  change _≤2*E.card at hb
  change _≤2*(1+(changes A d).card)
  omega
end CollatzLib.CycleShape.RankCost
