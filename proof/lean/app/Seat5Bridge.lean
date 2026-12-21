import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FinCases
import CollatzLib.SixApplyFinite
import CollatzLib.FiveRunLargest

/-!
This is a conditional result for CLZ-002. Cancellation is a hypothesis.
No assertion about the effective subspace theorem is used in this module.
-/

namespace CollatzLib.CycleShape.FiveRuns.Window

/-- The largest divisor of the magnitude that is coprime to six. The empty
supremum gives the convention `rough 0 = 0`. -/
def rough (u : ℤ) : ℕ := (u.natAbs.divisors.filter fun d => d.Coprime 6).sup id

theorem rough_spec {u : ℤ} (hu : 0 < u.natAbs) :
    (rough u).Coprime 6 ∧ rough u ∣ u.natAbs := by
  let s := u.natAbs.divisors.filter fun d => d.Coprime 6
  have hs : s.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hu.ne'⟩, by decide⟩⟩
  obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup s hs id
  have hu' : rough u = d := he
  rw [hu']
  have h := Finset.mem_filter.mp hd
  exact ⟨h.2, (Nat.mem_divisors.mp h.1).1⟩

theorem le_rough {u : ℤ} (hu : 0 < u.natAbs) {d : ℕ} (hc : d.Coprime 6)
    (hd : d ∣ u.natAbs) : d ≤ rough u :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hu.ne'⟩, hc⟩)

theorem rough_neg (u : ℤ) : rough (-u) = rough u := by
  simp only [rough, Int.natAbs_neg]

/-- The primitive case of the cancellation estimate in dimensions 2 through 5,
after clearing R(sum x) and raising to the power 80000. -/
def Cancellation (K : ℕ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → ℤ), 2 ≤ n → n ≤ 5 → whole x = 1 →
    (∀ S : Finset (Fin n), S.Nonempty → ∑ i ∈ S, x i ≠ 0) →
    (peak x)^80000 ≤ (K^(n-1) * rough (∑ i, x i) * ∏ i, rough (x i))^80000 *
      (peak x)^(n-1)

/-- Every set of positions can be represented in the list interface, even
when the values at two selected positions coincide. -/
private theorem select_if {n : ℕ} (x : Fin n → ℤ) (p : Fin n → Prop) [DecidablePred p] :
    Selection (List.ofFn x) (∑ i, if p i then 1 else 0)
      (∑ i, if p i then x i else 0) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, Finset.univ_eq_empty, Finset.sum_empty]
    exact .nil
  | succ n ih =>
    have tail := ih (fun i => x i.succ) (fun i => p i.succ)
    rw [List.ofFn_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    by_cases hp : p 0
    · rw [ite_eq_left hp, ite_eq_left hp, Nat.add_comm 1]
      exact .take tail _
    · rw [ite_eq_right hp, ite_eq_right hp, Nat.zero_add, zero_add]
      exact .skip tail _

theorem clean_finsets {n : ℕ} {x : Fin n → ℤ} (h : Clean (List.ofFn x))
    (S : Finset (Fin n)) (hne : S.Nonempty) : ∑ i ∈ S, x i ≠ 0 := by
  have hs := select_if x (fun i => i ∈ S)
  simp only [Finset.sum_boole, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Nat.cast_id] at hs
  intro he
  rw [he] at hs
  exact h S.card (Finset.card_pos.mpr hne) hs

private theorem peak_entry {ι : Type*} [Fintype ι] (v : ι → ℤ) (i : ι) :
    (v i).natAbs ≤ peak v := Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i)

namespace PrimitiveTuple

variable {n : ℕ} (t : PrimitiveTuple n)

/-- Discard the boundary term, as in the definition of nondegeneracy. -/
def dropBoundary : Fin n → ℤ := fun i => t.v i.succ

theorem tail_sum : ∑ i, t.dropBoundary i = -t.v 0 := by
  have h := t.total
  rw [Fin.sum_univ_succ] at h
  exact eq_neg_of_add_eq_zero_right h

theorem tail_whole : whole t.dropBoundary = 1 := by
  have hd (i : Fin n) : whole t.dropBoundary ∣ (t.dropBoundary i).natAbs :=
    Finset.gcd_dvd (f := fun j => (t.dropBoundary j).natAbs) (Finset.mem_univ i)
  have hsum : (whole t.dropBoundary : ℤ) ∣ ∑ i, t.dropBoundary i :=
    Finset.dvd_sum fun i _ => Int.ofNat_dvd_left.mpr (hd i)
  rw [t.tail_sum, dvd_neg, Int.ofNat_dvd_left] at hsum
  apply Nat.eq_one_of_dvd_one
  rw [← t.gcd_one]
  apply Finset.dvd_gcd
  intro i _
  exact Fin.cases hsum (fun j => hd j) i

theorem compare_peaks :
    peak t.dropBoundary ≤ peak t.v ∧ peak t.v ≤ 5 * peak t.dropBoundary := by
  have bound : peak t.dropBoundary ≤ 5 * peak t.dropBoundary :=
    Nat.le_mul_of_pos_left _ (by decide)
  have head : (t.v 0).natAbs ≤ 5 * peak t.dropBoundary := by
    calc
      (t.v 0).natAbs = (∑ i, t.dropBoundary i).natAbs := by rw [t.tail_sum, Int.natAbs_neg]
      _ ≤ ∑ i, (t.dropBoundary i).natAbs := Int.natAbs_sum_le _ _
      _ ≤ Finset.univ.card (α := Fin n) • peak t.dropBoundary :=
        Finset.sum_le_card_nsmul _ _ _ (fun i _ => peak_entry t.dropBoundary i)
      _ = n * peak t.dropBoundary := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ t.hi
  refine ⟨Finset.sup_le fun i _ => peak_entry t.v i.succ, ?_⟩
  apply Finset.sup_le
  intro i _
  exact Fin.cases head (fun j => (peak_entry t.dropBoundary j).trans bound) i

theorem tail_rough :
    rough (∑ i, t.dropBoundary i) * (∏ i, rough (t.dropBoundary i)) =
      ∏ i, rough (t.v i) := by
  rw [t.tail_sum, rough_neg, Fin.prod_univ_succ (fun i => rough (t.v i))]
  rfl

end PrimitiveTuple

set_option exponentiation.threshold 80000 in
/-- Integer arithmetic behind the strict height bound. The slack after
raising the rough gap to the eighth power is 80000 - (9999 * 8 + 4) = 4. -/
theorem height_of_gap {n K X H P M : ℕ} (hh : n ≤ 5) (hk : 1 ≤ K)
    (hp : 0 < H) (hm : 0 < M) (xh : X ≤ H) (hx : H ≤ M * X)
    (hc : X^80000 ≤ (K^(n-1) * P)^80000 * X^(n-1))
    (hg : P^10000 < H^9999) : H < (M * K^4)^20000 := by
  have k : K^(n-1) ≤ K^4 := Nat.pow_le_pow_right hk (by omega)
  have x : X^(n-1) ≤ H^4 :=
    (Nat.pow_le_pow_left xh _).trans (Nat.pow_le_pow_right hp (by omega))
  have p : P^80000 < H^79992 := by
    calc
      P^80000 = (P^10000)^8 := Nat.pow_mul P 10000 8
      _ < (H^9999)^8 := Nat.pow_lt_pow_left hg (by decide)
      _ = H^79992 := (Nat.pow_mul H 9999 8).symm
  have step : H^80000 ≤ (M * K^4)^80000 * (P^80000 * H^4) := by
    calc
      H^80000 ≤ (M * X)^80000 := Nat.pow_le_pow_left hx _
      _ = M^80000 * X^80000 := Nat.mul_pow M X _
      _ ≤ M^80000 * ((K^4 * P)^80000 * H^4) :=
        Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right P k) _) x))
      _ = _ := by rw [Nat.mul_pow (K^4), Nat.mul_pow M, Nat.mul_assoc, Nat.mul_assoc]
  apply (Nat.pow_lt_pow_iff_left (n := 4) (by decide)).mp
  apply Nat.lt_of_mul_lt_mul_right (a := H^79996)
  calc
    H^4 * H^79996 = H^80000 := (Nat.pow_add H 4 79996).symm
    _ ≤ _ := step
    _ < (M * K^4)^80000 * (H^79992 * H^4) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right p (Nat.pow_pos hp))
        (Nat.pow_pos (Nat.mul_pos hm (Nat.pow_pos hk)))
    _ = ((M * K^4)^20000)^4 * H^79996 := by
      rw [← Nat.pow_add H, ← Nat.pow_mul (M * K^4)]

namespace Cancellation

variable {K : ℕ}

theorem tuple_lt (h : Cancellation K) (hK : 1 ≤ K) {n : ℕ} (t : PrimitiveTuple n) :
    peak t.v < (5 * K^4)^20000 := by
  have he := h n t.dropBoundary t.lo t.hi t.tail_whole (clean_finsets t.nondeg)
  rw [Nat.mul_assoc, t.tail_rough] at he
  have gap := t.rough_gap (fun i => rough (t.v i)) (fun i => rough_spec (t.positive i))
  exact height_of_gap t.hi hK ((t.positive 0).trans_le (peak_entry t.v 0))
    (by decide : 0 < 5) t.compare_peaks.1 t.compare_peaks.2 he gap

theorem fewTermBound (h : Cancellation K) (hK : 1 ≤ K) : FewTermBound :=
  ⟨(5 * K^4)^20000, fun _ t => (h.tuple_lt hK t).le⟩

set_option exponentiation.threshold 10000 in
/-- For the four-term interface the omitted term must be B, because its
clean list is [A, E, F]. Swapping A and B preserves the other hypotheses. -/
theorem four_lt (h : Cancellation K) (hK : 1 ≤ K) (A B E F : ℤ)
    (ht : A+B+E+F = 0) (hclean : Clean [A,E,F]) (ha : A ≠ 0) (hb : B ≠ 0)
    (he : E ≠ 0) (hf : F ≠ 0)
    (hgcd : (((A.natAbs.gcd B.natAbs).gcd E.natAbs).gcd F.natAbs) = 1)
    (hgap : ∀ r s t z : ℕ, r.Coprime 6 → s.Coprime 6 → t.Coprime 6 → z.Coprime 6 →
      r ∣ A.natAbs → s ∣ B.natAbs → t ∣ E.natAbs → z ∣ F.natAbs →
      (r*s*t*z)^10000 < (max A.natAbs (max B.natAbs (max E.natAbs F.natAbs)))^9999) :
    max A.natAbs (max B.natAbs (max E.natAbs F.natAbs)) < (5 * K^4)^20000 := by
  let v : Fin 4 → ℤ := ![B,A,E,F]
  have peak_eq : peak v = max A.natAbs (max B.natAbs (max E.natAbs F.natAbs)) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_left _ _
      · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
    · exact max_le (peak_entry v 1)
        (max_le (peak_entry v 0) (max_le (peak_entry v 2) (peak_entry v 3)))
  have positive (i : Fin 4) : 0 < (v i).natAbs := by
    apply Int.natAbs_pos.mpr
    fin_cases i
    · exact hb
    · exact ha
    · exact he
    · exact hf
  have primitive : whole v = 1 := by
    have dvd (i : Fin 4) : whole v ∣ (v i).natAbs :=
      Finset.gcd_dvd (f := fun j => (v j).natAbs) (Finset.mem_univ i)
    apply Nat.eq_one_of_dvd_one
    rw [← hgcd]
    exact Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (dvd 1) (dvd 0)) (dvd 2)) (dvd 3)
  have total : ∑ i, v i = 0 := by
    rw [Fin.sum_univ_four]
    change B+A+E+F = 0
    rw [add_comm B A, ht]
  have clean : Clean (List.ofFn (fun i : Fin 3 => v i.succ)) := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    exact hclean
  have gap (r : Fin 4 → ℕ) (d : ∀ i, (r i).Coprime 6 ∧ r i ∣ (v i).natAbs) :
      (∏ i, r i)^10000 < (peak v)^9999 := by
    rw [Fin.prod_univ_four, Nat.mul_comm (r 0) (r 1), peak_eq]
    exact hgap (r 1) (r 0) (r 2) (r 3) (d 1).1 (d 0).1 (d 2).1 (d 3).1
      (d 1).2 (d 0).2 (d 2).2 (d 3).2
  rw [← peak_eq]
  exact h.tuple_lt hK (n := 3)
    ⟨v, by decide, by decide, positive, primitive, total, clean, gap⟩

theorem fourTermBound (h : Cancellation K) (hK : 1 ≤ K) : FourTermBound := by
  refine ⟨(5 * K^4)^20000, ?_⟩
  intro A B E F ht hc ha hb he hf hg hp
  exact (h.four_lt hK A B E F ht hc ha hb he hf hg hp).le

end Cancellation

#print axioms clean_finsets
#print axioms height_of_gap
#print axioms Cancellation.tuple_lt
#print axioms Cancellation.four_lt
#print axioms Cancellation.fewTermBound
#print axioms Cancellation.fourTermBound

end CollatzLib.CycleShape.FiveRuns.Window

