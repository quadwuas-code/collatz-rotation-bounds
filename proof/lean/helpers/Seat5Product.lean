import Seat5Limited

open NumberField
namespace Seat5

variable {n : ℕ}

/-- The per-place maximum. -/
noncomputable def localMax (v : ℚ → ℝ) (x : Fin n → ℚ) : ℝ := ⨆ j, v (x j)

/-- The factor is one if the coordinates are left unchanged. -/
noncomputable def factor (v : ℚ → ℝ) (x : Fin n → ℚ) (p : Option (Fin n)) : ℝ :=
  if p.isSome then v (∑ i, x i) / localMax v x else 1

/-- The selected coordinate is maximal whenever a row is replaced. -/
def maximizes (v : ℚ → ℝ) (x : Fin n → ℚ) (p : Option (Fin n)) : Prop :=
  ∀ j, p = some j → v (x j) = localMax v x

theorem normalized_at_place (v : ℚ → ℝ) (x : Fin n → ℚ) (p : Option (Fin n))
    (h : maximizes v x p) (hne : localMax v x ≠ 0) :
    (∏ i, v (frame p i ⬝ᵥ x) / localMax v x) =
      (∏ i, v (x i)) / localMax v x ^ n * factor v x p := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  cases p with
  | none => simp [frame, single_dotProduct, factor]
  | some k =>
    have hk := h k rfl
    have rest : (∏ i ∈ Finset.univ.erase k, v (frame (some k) i ⬝ᵥ x)) =
        ∏ i ∈ Finset.univ.erase k, v (x i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [frame, (Finset.mem_erase.mp hi).1.symm, single_dotProduct]
    rw [← Finset.mul_prod_erase _ (fun i => v (frame (some k) i ⬝ᵥ x)) (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ (fun i => v (x i)) (Finset.mem_univ k), rest, hk]
    simp only [frame, ↓reduceIte, one_dotProduct, factor, Option.isSome_some]
    field_simp


open Classical in
theorem normalized_three_places (v₂ v₃ : FinitePlace ℚ) (ne : v₂ ≠ v₃)
    (x : Fin n → ℚ) (p : Option (Fin n)) (q : FinitePlace ℚ → Option (Fin n))
    (hInf : maximizes Rat.infinitePlace x p) (h₂ : maximizes v₂ x (q v₂))
    (h₃ : maximizes v₃ x (q v₃)) (nInf : localMax Rat.infinitePlace x ≠ 0)
    (n₂ : localMax v₂ x ≠ 0) (n₃ : localMax v₃ x ≠ 0) :
    (∏ w : InfinitePlace ℚ, ∏ i, (w (frame p i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      (∏ v ∈ ({v₂,v₃} : Finset (FinitePlace ℚ)), ∏ i,
        v (frame (q v) i ⬝ᵥ x) / ⨆ j, v (x j)) =
    (∏ i, Rat.infinitePlace (x i) * v₂ (x i) * v₃ (x i)) /
      (localMax Rat.infinitePlace x * localMax v₂ x * localMax v₃ x) ^ n *
      (factor Rat.infinitePlace x p * factor v₂ x (q v₂) * factor v₃ x (q v₃)) := by
  rw [Fintype.prod_unique, show (default : InfinitePlace ℚ) = Rat.infinitePlace from rfl,
    Rat.isReal_infinitePlace.mult_eq_one, Finset.prod_pair ne]
  have mx (v : ℚ → ℝ) : (⨆ j, v (x j)) = localMax v x := rfl
  simp only [pow_one, mx, normalized_at_place _ _ _ hInf nInf,
    normalized_at_place _ _ _ h₂ n₂, normalized_at_place _ _ _ h₃ n₃,
    Finset.prod_mul_distrib, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Seat5

#print axioms Seat5.normalized_at_place
#print axioms Seat5.normalized_three_places
