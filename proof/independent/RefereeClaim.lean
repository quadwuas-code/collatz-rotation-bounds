import RefereeBridge
import Elementary

namespace Referee

theorem literal_claim (m k : ℕ)
    (gt : m > 1) (odd : m%2 = 1) (pos : k>0)
    (back : C^[k] m = m)
    (least : ∀ i, 0 < i → i < k → C^[i] m ≠ m)
    (minimum : ∀ i < k, m ≤ C^[i] m)
    (someShift : ∃ j, 0 < j ∧ j < a m k ∧
      (d m (a m k) j = 5 ∨ d m (a m k) j = 6)) :
    a m k < 20000000 * (3 + 24 * 2^(192^52 * 80000^4 * 18^3)) := by
  obtain ⟨j,jp,ja,hd⟩ := someShift
  rw [distance m (a m k) j (close m k odd back)] at hd
  apply Seat5.elementary_period gt odd pos _ _ _ (count m k) jp ja hd
  · rw [← ordinary]; exact back
  · intro i hi hk
    rw [← ordinary]; exact least i hi hk
  · intro i
    rw [← ordinary,← wrap back i]
    exact minimum _ (Nat.mod_lt i pos)

#print axioms Referee.literal_claim
#print Referee.literal_claim
end Referee
