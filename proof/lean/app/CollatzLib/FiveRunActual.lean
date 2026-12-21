import CollatzLib.FiveRunCircuit
import CollatzLib.FiveRunSizes
import CollatzLib.FullWordFacts
namespace CollatzLib.CycleShape.FiveRuns
open Collatz RankRate RankCost ValuationDistance
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

theorem large_budget {a b m:Nat}(f:ClockFacts a b m)(mp:0 < m)(long:2^40 ≤ a):
    1048576*(height m+2) ≤ (a:ℝ):=by
  let H:=157*(a.log2+1)+631
  have natcap:m ≤ 2^H:=(Nat.le_succ _).trans f.bits
  have logcap:=height_mono mp natcap
  have powh:height (2^H)=H:=by
    have h:=height_pow2 (x:=1) (by decide) H
    rw [Nat.mul_one,show height 1=0 by simp only [height,Nat.cast_one,Real.log_one,zero_div],add_zero] at h
    exact h
  rw [powh] at logcap
  have grow (j:Nat)(j40:40 ≤ j):1048576*(157*(j+1)+633) ≤ 2^j:=by
    induction j,j40 using Nat.le_induction with
    | base=>decide
    | succ j hj ih=>rw [Nat.pow_succ];omega
  have lo:40 ≤ a.log2:=(Nat.le_log2 f.apos.ne').mpr long
  have paid:1048576*(H+2) ≤ a:=(grow _ lo).trans (Nat.log2_self_le f.apos.ne')
  have re:(1048576:ℝ)*((H:ℝ)+2) ≤ a:=by exact_mod_cast paid
  linarith

theorem actual_budget_circuit {A:Nat}(w:RowReturn A)(odd:w.n%2=1)(minimum:∀j,w.n ≤ iterate j w.n)
    {k:Nat}(kp:0 < k)(ka:k < A*w.g)(five:oddHamming (A*w.g) w.n (hopIter k w.n)=5)
    (long:2^40 ≤ A*w.g):
    Nonempty (Circuit (A*w.g) (w.B*w.g) w.n) ∧ 2^(w.B*w.g) ≤ 2*3^(A*w.g) ∧
    1048576*(height w.n+2) ≤ ((A*w.g:Nat):ℝ):=by
  have f:=(full_facts w odd minimum).1
  obtain ⟨ap,back,time,first⟩:=first_raw_hops odd w.hk w.ret w.first
  rw [w.odd] at ap back time first;rw [w.half] at time
  exact ⟨true_circuit odd back time first kp ka five,f.near,large_budget f w.hn long⟩

end CollatzLib.CycleShape.FiveRuns
