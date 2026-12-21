import CollatzLib.FiveRunPeriod
import CollatzLib.SixActualFinite
import Seat5Application

/-!
Application to both original extraction proofs and their actual RowReturn
hypotheses. This file must not be compiled using the abbreviated replay.
-/

set_option exponentiation.threshold 20000
namespace CollatzLib.CycleShape.FiveRuns
open Collatz RankRate RankCost ValuationDistance Window Seat5Subspace

/-- Fixed-cap version of the four-term transfer, using the signed tuple
and the ordering of the last two divisors in the original witness. -/
theorem witness_cap {a K : ℕ} (cancel : Cancellation K) (pk : 0 < K)
    (w : Circuit.Witness a) :
    tubeHeight w.L w.F w.K w.g w.h w.u ≤ (5*K^4)^20000 := by
  obtain ⟨A,B,E,F,total,clean,am,bm,em,fm⟩ := w.clean_signed
  have up := w.positive.2.2
  have gt : F.natAbs ≤ E.natAbs := by
    rw [fm, em]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have ht : max A.natAbs (max B.natAbs (max E.natAbs F.natAbs)) =
      tubeHeight w.L w.F w.K w.g w.h w.u := by
    rw [max_eq_left gt,am,bm,em]
    rfl
  have nz {v : ℤ} {j : ℕ} (eq : v.natAbs=j) (jp : 0<j) : v≠0 :=
    Int.natAbs_pos.mp (eq ▸ jp)
  have grd : (((A.natAbs.gcd B.natAbs).gcd E.natAbs).gcd F.natAbs)=1 := by
    rw [am,bm,em,fm, Nat.gcd_assoc _ (2^w.K*w.u), Nat.gcd_comm (2^w.K*w.u),
        ← Nat.gcd_assoc]
    exact w.primitive
  rw [←ht]
  apply le_of_lt
  apply cancel.four_lt pk A B E F total clean
    (nz am (Nat.mul_pos (Nat.pow_pos (by decide : 0<3)) w.positive.1))
    (nz bm (Nat.mul_pos (Nat.two_pow_pos _) w.positive.2.1))
    (nz em (Nat.mul_pos (Nat.two_pow_pos _) up)) (nz fm up) grd
  intro r s t z rc sc tc zc rd sd td zd
  rw [am] at rd
  rw [bm] at sd
  rw [em] at td
  rw [fm] at zd
  rw [ht,show r*s*t*z=r*s*z*t by ring]
  exact w.saving r s z t rc sc zc tc rd sd zd td

def FiveOrSixBound (b : ℕ) : Prop :=
  ∀ {a : ℕ} (w : RowReturn a), w.n%2=1 → (∀ j, w.n ≤ iterate j w.n) →
    ∀ k, 0 < k → k < a*w.g →
    (oddHamming (a*w.g) w.n (hopIter k w.n) = 5 ∨
     oddHamming (a*w.g) w.n (hopIter k w.n) = 6) →
    a*w.g < 20000000*(3+24*b)

theorem five_or_six_of_cancellation {K b : ℕ} (hb : 200000 ≤ b)
    (rate : K = 2^(6*b)) (pk : 0 < K) (cancel : Cancellation K) :
    FiveOrSixBound b := by
  intro a w odd low k kp ka mismatch
  apply period_with_short_case (Nat.le_trans (by decide : 4096 ≤ 200000) hb) rate.le
  intro long
  rcases mismatch with five | six
  · obtain ⟨v⟩ := genuine_five_witness w odd low kp ka five long
    exact ⟨_, v.unbounded, witness_cap cancel pk v⟩
  · obtain ⟨_,z,growth⟩ := SixPrice.genuine_six_tuple w odd low kp ka six long
    exact ⟨_, growth, (cancel.tuple_lt pk z).le⟩

theorem five_or_six_from_effective
    (effective : Seat5EffectiveSpec.schmidt_subspace_effective) :
    FiveOrSixBound Seat5.B :=
  @five_or_six_of_cancellation Seat5.K Seat5.B Seat5.B_large Seat5.K_eq
    Seat5.positive_K (Seat5.effective_cancel effective)

#print axioms witness_cap
#print axioms five_or_six_of_cancellation
#print axioms five_or_six_from_effective
end CollatzLib.CycleShape.FiveRuns
