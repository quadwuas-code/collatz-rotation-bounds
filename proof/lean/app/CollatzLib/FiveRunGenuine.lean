import CollatzLib.AllFiveLocal
import CollatzLib.FiveRunOutput
namespace CollatzLib.CycleShape.FiveRuns
open Collatz RankRate RankCost ValuationDistance
/-- Unconditional explicit signed primitive equation and height gap. No
Evertse hypothesis and no condition on shift order. -/
theorem genuine_five_witness {A:Nat}(w:RowReturn A)(odd:w.n%2=1)(minimum:∀j,w.n ≤ iterate j w.n)
    {k:Nat}(kp:0 < k)(ka:k < A*w.g)(five:oddHamming (A*w.g) w.n (hopIter k w.n)=5)
    (long:2^40 ≤ A*w.g):Nonempty (Circuit.Witness (A*w.g)):=by
  obtain ⟨c,small⟩:=actual_five_local_height w odd minimum kp ka five long
  have f:=(full_facts w odd minimum).1
  have budget:=large_budget f w.hn long
  have hp:height w.n ≤ ((A*w.g:Nat):ℝ):=by have z:=height_nonneg w.hn;linarith
  have exactPow:height (2^(A*w.g))=((A*w.g:Nat):ℝ):=by
    have x:=height_pow2 (x:=1) (by decide) (A*w.g)
    rw [Nat.mul_one,show height 1=0 by simp only [height,Nat.cast_one,Real.log_one,zero_div],add_zero] at x
    exact x
  have smallM:w.n ≤ 2^(A*w.g):=by
    by_contra! bad
    have pos:0<((2^(A*w.g):Nat):ℝ):=by positivity
    have cmp:height (2^(A*w.g)) < height w.n:=by
      dsimp only [height]
      exact div_lt_div_of_pos_right (Real.log_lt_log pos (by exact_mod_cast bad)) (Real.log_pos (by norm_num))
    rw [exactPow] at cmp;linarith
  have wi:=c.normalized_witness w.hn smallM f.above small
  exact wi
end CollatzLib.CycleShape.FiveRuns
