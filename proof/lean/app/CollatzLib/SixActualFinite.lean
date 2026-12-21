import CollatzLib.SixActualGenuine
namespace CollatzLib.CycleShape.FiveRuns.SixPrice
open Collatz RankRate RankCost ValuationDistance Window
/-- Fixed arities, primes {2,3}: the named external premise, not an axiom. -/
theorem six_periods_bounded (ev:FewTermBound):∃N:Nat,∀{A:Nat}(w:RowReturn A),
    w.n%2=1→(∀j,w.n ≤ iterate j w.n)→∀k,0 < k→k < A*w.g→
    oddHamming (A*w.g) w.n (hopIter k w.n)=6→A*w.g < N:=by
  obtain ⟨C,cap⟩:=ev
  refine ⟨max (C^1000) (2^40),?_⟩
  intro A w odd low k kp ka six
  by_cases long:2^40≤A*w.g
  · obtain ⟨n,z,cheap⟩:=genuine_six_tuple w odd low kp ka six long
    have o:A*w.g < (peak z.v)^1000:=(Nat.lt_two_pow_self.trans cheap)
    exact (o.trans_le (Nat.pow_le_pow_left (cap n z) _)).trans_le (le_max_left ..)
  · exact (lt_of_not_ge long).trans_le (le_max_right ..)

theorem six_minima_finite (ev:FewTermBound):
    {m:Nat|∃A:Nat,∃w:RowReturn A,w.n=m ∧ m%2=1 ∧ (∀j,m ≤ iterate j m) ∧
      ∃k,0 < k ∧ k < A*w.g ∧ oddHamming (A*w.g) m (hopIter k m)=6}.Finite:=by
  obtain ⟨N,bound⟩:=six_periods_bounded ev
  let T:Nat:=2^(157*(N.log2+1)+631)
  apply (Set.finite_Iic T).subset
  rintro m ⟨A,w,rfl,odd,low,k,kp,ka,sd⟩
  have cap:=bound w odd low k kp ka sd
  have l:=(full_facts w odd low).1.bits
  have ap:=kp.trans ka;have np:=ap.trans cap
  have monotone:(A*w.g).log2 ≤ N.log2:=(Nat.le_log2 np.ne').mpr ((Nat.log2_self_le ap.ne').trans cap.le)
  change w.n ≤ 2^(157*(N.log2+1)+631)
  exact (Nat.le_succ _).trans (l.trans (Nat.pow_le_pow_right (by decide) (by omega)))
end CollatzLib.CycleShape.FiveRuns.SixPrice
