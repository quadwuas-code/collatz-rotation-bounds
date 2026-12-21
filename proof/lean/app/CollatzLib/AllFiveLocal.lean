import CollatzLib.FiveRunActual
import CollatzLib.FiveRunLocal
import CollatzLib.AllFiveCases
import CollatzLib.FiveRunIdentity
namespace CollatzLib.CycleShape.FiveRuns
open Collatz RankRate RankCost ValuationDistance
theorem circuit_forces_endpoint {a b m:Nat}(c:Circuit a b m)(near:2^b ≤ 2*3^a)
    (ap:0 < a)(mp:0 < m)(big:1048576*(height m+2) ≤ (a:ℝ)):c.SmallEndpoint:=by
  obtain ⟨tau,t5,hit⟩:=c.minY
  have bits:∀i∈(c.shape tau).signs,i ≤ 1:=by
    intro i hi;rcases c.shape_bits tau i hi with h|h <;> omega
  have pos:0 < val lap c.chart:=by rw [c.lap_value];exact_mod_cast ap
  have price:=five_run_price (x:=c.chart) (c.shape_len tau) bits t5 pos
    (c.real_core near mp tau t5 hit big) (c.signed_strip near mp tau)
  exact c.price_endpoint near mp tau price

/-- Exact, unrestricted-in-shift-order five-mismatch theorem for the
true odd minimum of a primitive nonstandard cycle in the large-period
tail. No independent height, rational clock, or model assumptions. -/
theorem actual_five_local_height {A:Nat}(w:RowReturn A)(odd:w.n%2=1)(minimum:∀j,w.n ≤ iterate j w.n)
    {k:Nat}(kp:0 < k)(ka:k < A*w.g)(five:oddHamming (A*w.g) w.n (hopIter k w.n)=5)
    (long:2^40 ≤ A*w.g):
    ∃c:Circuit (A*w.g) (w.B*w.g) w.n,c.SmallEndpoint:=by
  obtain ⟨⟨c⟩,near,big⟩:=actual_budget_circuit w odd minimum kp ka five long
  exact ⟨c,circuit_forces_endpoint c near (kp.trans ka) w.hn big⟩
end CollatzLib.CycleShape.FiveRuns
