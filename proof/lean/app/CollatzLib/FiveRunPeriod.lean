import CollatzLib.FiveRunGenuine
import CollatzLib.FiveRunLargest
namespace CollatzLib.CycleShape.FiveRuns
open Collatz RankRate RankCost ValuationDistance

/-- Once Evertse's explicitly named four-term finiteness theorem is
supplied, the periods admitting five unequal odd-valuation entries on
ANY proper shift are uniformly bounded, with no condition on shift order.
This theorem is separate from the frozen NoOtherCycle target. -/
theorem five_periods_bounded (ev:FourTermBound):∃N:Nat,∀{A:Nat}(w:RowReturn A),
    w.n%2=1→(∀j,w.n ≤ iterate j w.n)→∀k,0 < k→k < A*w.g→
    oddHamming (A*w.g) w.n (hopIter k w.n)=5→A*w.g < N:=by
  obtain ⟨N,caps⟩:=external_period_cap ev
  refine ⟨max N (2^40),?_⟩
  intro A w odd minimum k kp ka five
  by_cases long:2^40 ≤ A*w.g
  · have wi:=genuine_five_witness w odd minimum kp ka five long
    exact (caps _ wi).trans_le (le_max_left ..)
  · exact (lt_of_not_ge long).trans_le (le_max_right ..)

/-- A positive deterministic cycle has a unique least element and is
determined by that element. The only external hypothesis is FourTermBound. -/
theorem five_minima_finite (ev:FourTermBound):
    {m:Nat|∃A:Nat,∃w:RowReturn A,w.n=m ∧ m%2=1 ∧ (∀j,m ≤ iterate j m) ∧
      ∃k,0 < k ∧ k < A*w.g ∧ oddHamming (A*w.g) m (hopIter k m)=5}.Finite:=by
  obtain ⟨N,bound⟩:=five_periods_bounded ev
  let T:Nat:=2^(157*(N.log2+1)+631)
  apply (Set.finite_Iic T).subset
  rintro m ⟨A,w,rfl,odd,low,k,kp,ka,sd⟩
  have cap:=bound w odd low k kp ka sd
  have l:=(full_facts w odd low).1.bits
  have ap:=kp.trans ka;have np:=ap.trans cap
  have monotone:(A*w.g).log2 ≤ N.log2:=(Nat.le_log2 np.ne').mpr ((Nat.log2_self_le ap.ne').trans cap.le)
  change w.n ≤ 2^(157*(N.log2+1)+631)
  exact (Nat.le_succ _).trans (l.trans (Nat.pow_le_pow_right (by decide) (by omega)))
end CollatzLib.CycleShape.FiveRuns
