import CollatzLib.SixActualTwo
import CollatzLib.SixAllCases
namespace CollatzLib.CycleShape.FiveRuns.SixPrice
open Collatz RankRate RankCost ValuationDistance Actual Window
/-- No Diophantine premise: from the six mismatching odd exponents and
a genuine large primitive cycle, extract one of FOUR arities of
primitive nondegenerate additive integer relations, with a proved
rough-factor deficit and exponentially large maximum. -/
theorem genuine_six_tuple {A:Nat}(w:RowReturn A)(odd:w.n%2=1)(minimum:∀j,w.n ≤ iterate j w.n)
    {k:Nat}(kp:0 < k)(ka:k < A*w.g)(six:oddHamming (A*w.g) w.n (hopIter k w.n)=6)
    (long:2^40 ≤ A*w.g):∃n,∃z:PrimitiveTuple n,2^(A*w.g) < (peak z.v)^1000:=by
  let a:=A*w.g;let m:=w.n;let e0:=allowance a
  obtain ⟨ap,back,time,first⟩:=first_raw_hops odd w.hk w.ret w.first
  rw [w.odd] at ap back time first;rw [w.half] at time
  obtain ⟨c,_⟩:=true_necklace (by decide:0 < 6) odd back time first kp ka six
  have f:=(full_facts w odd minimum).1
  obtain ⟨hm,bg,fg⟩:=budget f w.hn long
  have al:e0 ≤ a:=by change 1048576*e0 ≤ a at bg;omega
  have mc:m ≤ 2^a:=by
    have lim:m+1 ≤ 2^(157*(a.log2+1)+631):=f.bits
    have rhs:157*(a.log2+1)+631 ≤ a:=by dsimp only [e0,allowance] at al;omega
    exact (Nat.le_succ _).trans (lim.trans (Nat.pow_le_pow_right (by decide) rhs))
  obtain ⟨tau,tl,ymin⟩:=c.minY
  have re:(1048576:ℝ)*(e0:ℝ) ≤ (a:ℝ):=by exact_mod_cast bg
  have core0:=core c f.near w.hn (e0:ℝ) re hm tl ymin
  have saved:=saved_of_no_escape (no_six_escape _ core0 (bits_length c) (fun _ h=>bits_le c h) tl)
  have b0:1 ≤ e0:=by dsimp only [e0,allowance];omega
  have hl:1 ≤ (e0:ℝ):=by exact_mod_cast b0
  have paid:Nonempty (RawPaid a):=by
    rcases saved with ⟨i,v,z,h,low⟩|⟨i,v,u,z,zz,h,guard,low⟩
    · exact one_raw c f.near mc f.above _ hl i v z h low
    · exact two_raw c f.near mc f.above _ hl fg i v u z zz h guard low
  obtain ⟨p⟩:=paid;obtain ⟨z,good⟩:=kernel_tuple p.indexed
  exact ⟨_,z,good⟩
end CollatzLib.CycleShape.FiveRuns.SixPrice
