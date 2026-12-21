import CollatzLib.FiveRunOutput
import CollatzLib.FiveRunSigns
namespace CollatzLib.CycleShape.FiveRuns
open Collatz
/-- External finiteness applies to the primitive signed *terms*, not to
their factorization. A bounded tuple height forces the period to be bounded
even if a tuple could have more than one underlying panel description. -/
theorem period_from_height {a H K:Nat}(large:2^a < H^1000)(bound:H ≤ K):
    a < 1000*(K.log2+1):=by
  have kb:K < 2^(K.log2+1):=Nat.lt_log2_self
  have cap:H^1000 ≤ (2^(K.log2+1))^1000:=Nat.pow_le_pow_left (bound.trans kb.le) _
  have all:=large.trans_le cap
  rw [←pow_mul] at all
  have al:= (Nat.pow_lt_pow_iff_right (by decide:1 < 2)).mp all
  simpa only [Nat.mul_comm] using al
end CollatzLib.CycleShape.FiveRuns
