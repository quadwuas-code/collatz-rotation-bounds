import Theorems.Bridge.Northcott
import Lib.LinearAlgebra.Denominator.Basic
import Seat5EffectiveSpec

/-!
Experimental consequences of the exact upstream statement. It is an explicit
argument below. The two imported auxiliary proofs are compiled from upstream.
-/

open Height NumberField Module

namespace Seat5

/-- Clearing denominators and removing the common factor preserves the projective
height. Hence the height bound controls every integer coefficient individually. -/
theorem primitive_normal {n : ℕ} {x y : Fin n → ℚ} {B : ℝ}
    (hy : y ≠ 0) (orthogonal : y ⬝ᵥ x = 0) (bound : logHeight y ≤ B) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ Finset.univ.gcd z = 1 ∧
      ((↑) ∘ z : Fin n → ℚ) ⬝ᵥ x = 0 ∧ ∀ i, |(z i : ℝ)| ≤ Real.exp B := by
  have : Nonempty (Fin n) := (Function.ne_iff.mp hy).nonempty
  obtain ⟨m, hm, a, ha⟩ := Submodule.exists_intCast_eq_nsmul y
  have ma : ((↑) ∘ a : Fin n → ℚ) = (m : ℚ) • y := by
    rw [ha, Nat.cast_smul_eq_nsmul]
  have mq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have ha0 : ((↑) ∘ a : Fin n → ℚ) ≠ 0 := ma ▸ smul_ne_zero mq hy
  obtain ⟨z, hz, hg⟩ := Finset.univ.extract_gcd a Finset.univ_nonempty
  let g : ℚ := (Finset.univ.gcd a : ℤ)
  have gz : ((↑) ∘ a : Fin n → ℚ) = g • ((↑) ∘ z : Fin n → ℚ) := by
    ext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, g, hz i (Finset.mem_univ _),
      Int.cast_mul]
  have g0 : g ≠ 0 := fun h => ha0 (by rw [gz, h, zero_smul])
  have z0 : z ≠ 0 := fun h => ha0 (by
    rw [gz, h]
    have zero : ((↑) ∘ (0 : Fin n → ℤ) : Fin n → ℚ) = 0 := by ext; simp
    rw [zero, smul_zero])
  refine ⟨z, z0, hg, ?_, fun i ↦ ?_⟩
  · apply (smul_eq_zero_iff_right g0).mp
    rw [← smul_dotProduct, ← gz, ma, smul_dotProduct, orthogonal, smul_zero]
  · have h : logHeight ((↑) ∘ z : Fin n → ℚ) ≤ B := by
      rw [← logHeight_smul_eq_logHeight _ g0, ← gz, ma, logHeight_smul_eq_logHeight _ mq]
      exact bound
    rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hg] at h
    refine le_trans ?_ ((Real.le_exp_log _).trans (Real.exp_le_exp.mpr h))
    exact_mod_cast Finite.le_ciSup (fun j => |z j|) i

/-- Coefficient vectors for the coordinates and the sum. -/
def rows (n : ℕ) : Finset (Fin n → ℚ) :=
  insert 1 (Finset.univ.image fun i : Fin n => Pi.single i 1)

theorem rows_height {n : ℕ} {l : Fin n → ℚ} (hl : l ∈ rows n) :
    logHeight (Fin.cons 1 l : Fin (n + 1) → ℚ) ≤ 0 := by
  let u : Fin (n + 1) → ℚ := Fin.cons 1 l
  have bits (j : Fin (n + 1)) : u j = 0 ∨ u j = 1 := by
    cases j using Fin.cases with
    | zero => simp [u]
    | succ i =>
      simp only [u, Fin.cons_succ]
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · simp
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hl'
        by_cases hk : i = k <;> simp [hk]
  let f : Fin (n + 1) → Fin 2 := fun i => if u i = 0 then 0 else 1
  have eq : u = ![(0 : ℚ), 1] ∘ f := by
    ext i
    rcases bits i with h | h <;> simp [f, h]
  change logHeight u ≤ 0
  rw [eq]
  exact (logHeight_comp_le _ _).trans_eq ((logHeight₁_eq_logHeight _).symm.trans logHeight₁_zero)

/-- The exact specialization of the size parameter. The exponent remains
symbolic to avoid constructing an enormous natural number. -/
noncomputable def threshold (n t : ℕ) : ℝ :=
  2 ^ ((16 * (n + (rows n).card + 1)) ^ (3 * n + 37) * (t + 1) ^ 4 *
    (Nat.log 2 ((1 + 1) * (t + 1)) + 1) ^ 3)

/-- The input still includes the local product bound and the height threshold.
The conclusion is a primitive integer relation with a uniform coefficient bound. -/
theorem rational_relation (effective : Seat5EffectiveSpec.schmidt_subspace_effective)
    {n : ℕ} (S : Finset (FinitePlace ℚ))
    (L : InfinitePlace ℚ → Fin n → Fin n → ℚ) (M : FinitePlace ℚ → Fin n → Fin n → ℚ)
    (imem : ∀ w i, L w i ∈ rows n) (fmem : ∀ v ∈ S, ∀ i, M v i ∈ rows n)
    (iind : ∀ w, LinearIndependent ℚ (L w)) (find : ∀ v ∈ S, LinearIndependent ℚ (M v))
    (t : ℕ) {x : Fin n → ℚ} (hx : x ≠ 0) {H : ℝ} (hle : mulHeight x ≤ H)
    (small : (∏ w : InfinitePlace ℚ, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(n + 1 / (t + 1)) : ℝ))
    (large : threshold n t *
      (1 + Real.log |(discr ℚ : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal))
        ≤ Real.log H) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ Finset.univ.gcd z = 1 ∧
      ((↑) ∘ z : Fin n → ℚ) ⬝ᵥ x = 0 ∧ ∀ i, |(z i : ℝ)| ≤ Real.exp (4 ^ n * (n + 1 : ℝ) ^ 2) := by
  have height (l : Fin n → ℚ) (hl : l ∈ rows n) :
      logHeight (Fin.cons 1 l : Fin (n + 1) → ℚ) / (↑(1 : ℕ) : ℝ) ≤ 0 := by
    simpa only [Nat.cast_one, div_one] using rows_height hl
  obtain ⟨y, hy, hdot, hb⟩ := effective (K := ℚ) (d := 1) (η := 0)
    (Module.finrank_self ℚ) (rows n) rfl height S L M imem fmem iind find t hx hle small
    (by simpa only [threshold, Nat.cast_one, div_one, add_zero] using large)
  apply primitive_normal hy hdot
  simpa only [Nat.cast_one, div_one, add_zero, mul_one] using hb

/-- No change for `none`, or replace the chosen coordinate by the sum. -/
def frame {n : ℕ} (p : Option (Fin n)) (i : Fin n) : Fin n → ℚ :=
  if p = some i then 1 else Pi.single i 1

theorem frame_mem {n : ℕ} (p : Option (Fin n)) (i : Fin n) : frame p i ∈ rows n := by
  unfold frame rows
  split
  · exact Finset.mem_insert_self ..
  · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem frame_independent {n : ℕ} (p : Option (Fin n)) :
    LinearIndependent ℚ (frame p) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  have eq (j : Fin n) : ∑ i, g i * frame p i j = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hg j
  have pivot (k : Fin n) (hk : p = some k) : g k = 0 := by
    have e := eq k
    rw [Finset.sum_eq_single k] at e
    · simpa [frame, hk] using e
    · intro i _ hi
      simp [frame, hk, Ne.symm hi]
    · simp
  intro j
  have e := eq j
  rw [Finset.sum_eq_single j] at e
  · by_cases h : p = some j
    · exact pivot j h
    · simpa [frame, h] using e
  · intro i _ hi
    by_cases h : p = some i
    · simp [pivot _ h]
    · simp [frame, h, Ne.symm hi]
  · simp

open Classical in
set_option maxHeartbeats 700000 in
/-- Two prime places and arbitrary row replacements, with an explicit integer
dot product. In particular t may be 79999 in dimensions two through five. -/
theorem two_three_relation (effective : Seat5EffectiveSpec.schmidt_subspace_effective)
    {n : ℕ} (v₂ v₃ : FinitePlace ℚ)
    (h₂ : Ideal.absNorm v₂.maximalIdeal.asIdeal = 2)
    (h₃ : Ideal.absNorm v₃.maximalIdeal.asIdeal = 3)
    (p : Option (Fin n)) (q : FinitePlace ℚ → Option (Fin n))
    (t : ℕ) (a : Fin n → ℤ) (ha : a ≠ 0)
    (H : ℝ) (hle : mulHeight ((↑) ∘ a : Fin n → ℚ) ≤ H)
    (small : let x : Fin n → ℚ := (↑) ∘ a
             (∏ w : InfinitePlace ℚ, ∏ i, (w (frame p i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
              ∏ v ∈ ({v₂,v₃} : Finset (FinitePlace ℚ)), ∏ i,
                v (frame (q v) i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(n + 1 / (t + 1)) : ℝ))
    (large : threshold n t * (1 + (Real.log 2 + Real.log 3)) ≤ Real.log H) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ Finset.univ.gcd z = 1 ∧ z ⬝ᵥ a = 0 ∧
      ∀ i, |(z i : ℝ)| ≤ Real.exp (4 ^ n * (n + 1 : ℝ) ^ 2) := by
  have ne : v₂ ≠ v₃ := fun h => by rw [h, h₃] at h₂; contradiction
  have hx : ((↑) ∘ a : Fin n → ℚ) ≠ 0 := by simpa [funext_iff] using ha
  obtain ⟨z, hz, hg, hdot, hb⟩ := rational_relation effective {v₂, v₃}
    (fun _ => frame p) (fun v => frame (q v)) (fun _ => frame_mem p)
    (fun v _ => frame_mem (q v)) (fun _ => frame_independent p)
    (fun v _ => frame_independent (q v)) t hx hle small
    (by
      rw [Rat.numberField_discr, Int.cast_one, abs_one, Real.log_one, add_zero,
        Finset.sum_pair ne, h₂, h₃]
      simpa only [Nat.cast_ofNat] using large)
  refine ⟨z, hz, hg, ?_, hb⟩
  simp only [dotProduct, Function.comp_apply] at hdot
  unfold dotProduct
  exact_mod_cast hdot

#print axioms Seat5.frame_independent
#print axioms Seat5.two_three_relation
end Seat5

#print axioms Theorems.Bridge.finite_setOf_logHeight_le
#print axioms Submodule.exists_intCast_eq_nsmul
#print axioms Seat5.primitive_normal
#print axioms Seat5.rows_height
#print axioms Seat5.rational_relation
