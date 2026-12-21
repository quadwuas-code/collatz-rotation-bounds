import CollatzLib.CycleBounds

namespace CollatzLib.CycleShape
open Collatz

set_option maxRecDepth 8192 in
/-- A small certified basin; its purpose is to exclude whole cycle shapes
with unbounded starting value, not extrapolate from a search over starts. -/
theorem basin32 (v : ℕ) (hp : 0 < v) (hb : v < 32) : ∃ d, Standard (iterate d v) := by
  have cert : ∀ i : Fin 32, i.val = 0 ∨ Standard (iterate 112 i.val) := by decide
  exact ⟨112,(cert ⟨v,hb⟩).resolve_left hp.ne'⟩

theorem counts_le_sixteen {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (hc : iterate k n = n)
    (ha : oddSteps (trace k n) ≤ 16) : Standard n := by
  have cert : ∀ a : Fin 17, a.val = 0 ∨
      (2^(Nat.log2 (3^a.val)) ≤ 3^a.val ∧
       97^a.val < 2^(Nat.log2 (3^a.val)+1)*32^a.val) := by decide
  have ⟨hl,hu⟩ := (cert ⟨_,by omega⟩).resolve_left (cycle_has_odd hn hk hc).ne'
  exact excluded_by_min_gap hn hk hc basin32 hl hu
end CollatzLib.CycleShape
