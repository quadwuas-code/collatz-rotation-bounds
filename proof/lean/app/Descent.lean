import Denominator
import Reindex

/-!
The induction is conditional on a precisely stated small-relation theorem over
primitive tuples. All shorter supports are normalized before calling that theorem.
-/
set_option exponentiation.threshold 80000
namespace Seat5Subspace
open CollatzLib.CycleShape.FiveRuns.Window

variable {K A : ℕ} {ι : Type} [DecidableEq ι]

def PaidList (K : ℕ) (s : Finset ι) (x : ι → ℤ) : Prop :=
  (mag s x)^80000 ≤ (K^(s.card-1)*cost s x)^80000 * (mag s x)^(s.card-1)

/-- A primitive application either pays the claimed estimate or provides
a nonzero relation on the same support of the unnormalized input. -/
theorem paid_or_relation (r : FinRelation K A) (pk : 0 < K)
    {s : Finset ι} {x : ι → ℤ} (lo : 2 ≤ s.card) (hi : s.card ≤ 5)
    (clean : CleanOn s x) :
    PaidList K s x ∨ ∃ b : ι → ℤ, (∃ k ∈ s, b k ≠ 0) ∧
      (∀ i ∈ s, (b i).natAbs ≤ A) ∧ (∑ i ∈ s, b i * x i) = 0 := by
  have ne := Finset.card_pos.mp (show 0 < s.card by omega)
  have hp := mag_pos clean ne
  obtain ⟨g,y,eg,gp,_,cy,prime,mag_eq,total,factors,liftRel⟩ :=
    normalize_support ne clean
  let R := rough (∑ i ∈ s, y i) * ∏ i ∈ s, rough (y i)
  have scale : g*R ≤ cost s x := normalized_cost eg total factors
  by_cases large : K < mag s y
  · by_cases gap : R^80000 * mag s y < (mag s y)^80000
    · right
      obtain ⟨b,hn,hb,rel⟩ := r.on_support s y lo hi prime cy large gap
      exact ⟨b,hn,hb,liftRel b rel⟩
    · left
      apply easy_cost lo hp pk
      have cmp : mag s y ≤ mag s x := mag_eq.symm ▸ Nat.le_mul_of_pos_left _ gp
      calc
        _ = g^80000 * (mag s y)^80000 := by rw [mag_eq, Nat.mul_pow]
        _ ≤ g^80000 * (R^80000 * mag s y) :=
          Nat.mul_le_mul_left _ (Nat.le_of_not_gt gap)
        _ = (g*R)^80000 * mag s y := by rw [Nat.mul_pow g R, Nat.mul_assoc]
        _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left scale _) cmp
  · left
    apply small_cost lo hp pk
    have rp : 0 < R := Nat.mul_pos (rough_pos (cy _ (fun _ h => h) ne))
      (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi' =>
        (rough_pos (cy.ne_zero hi')).ne'))
    rw [mag_eq, Nat.mul_comm g]
    exact Nat.mul_le_mul (Nat.le_of_not_gt large) ((Nat.le_mul_of_pos_right _ rp).trans scale)

/-- Two disjoint children consume at most their parent's budget. -/
theorem FinRelation.paid (r : FinRelation K A) (pk : 0 < K) (pa : 0 < A)
    (budget : costFactor A * (2*A) ≤ K) (s : Finset ι) (x : ι → ℤ)
    (ne : s.Nonempty) (hi : s.card ≤ 5) (clean : CleanOn s x) :
    PaidList K s x := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    have sn := Finset.card_pos.mpr ne
    by_cases one : s.card = 1
    · simpa only [PaidList, one, Nat.sub_self, pow_zero, one_mul, mul_one]
        using Nat.pow_le_pow_left (one_entry clean one) 80000
    have lo : 2 ≤ s.card := by omega
    rcases paid_or_relation r pk lo hi clean with good | ⟨b,⟨k,hk,nz⟩,hb,rel⟩
    · exact good
    obtain ⟨u,us,un,ku,cy,cv,cs,cz⟩ := split_clean clean rel hk nz
    obtain ⟨ltu,ltv,total⟩ := split_sizes hk us un ku
    have vn : (s \ u).Nonempty := ⟨k, Finset.mem_sdiff.mpr ⟨hk, ku⟩⟩
    have vu : s \ u ⊆ s := Finset.sdiff_subset
    have cut₁ : u ⊂ s := ⟨us, fun h => ku (h hk)⟩
    have cut₂ : s \ u ⊂ s := ⟨vu, fun h => (Nat.not_le_of_lt ltv) (Finset.card_le_card h)⟩
    have left := ih u cut₁ _ un (ltu.le.trans hi) cy
    have right := ih (s \ u) cut₂ x vn (ltv.le.trans hi) cv
    have cmp := cost_split pa (hb k hk) hb us hi un vn cy cv cs cz nz
    have y := mag_transform (x := x) pa (hb k hk) hb us
    have z : mag (s \ u) x ≤ 2*A*mag s x :=
      (mag_subset vu).trans (Nat.le_mul_of_pos_left _ (by omega))
    have le : u.card-1 + ((s \ u).card-1) ≤ 80000 := by omega
    have idx : u.card-1 + ((s \ u).card-1) + 1 = s.card-1 := by
      have := Finset.card_pos.mpr vn
      have := Finset.card_pos.mpr un
      omega
    have result := merge_cost (q := 80000) (mag_pos clean ne) (cost_pos cy un)
      (cost_pos cv vn) (by omega) budget le y z cmp left right
    rw [idx] at result
    exact result

theorem FinRelation.cancellation (r : FinRelation K A) (pk : 0 < K) (pa : 0 < A)
    (budget : costFactor A * (2*A) ≤ K) : Cancellation K := by
  intro n x lo hi prim nz
  have ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have clean : CleanOn Finset.univ x := fun t _ ht => nz t ht
  have p := r.paid pk pa budget Finset.univ x ne (by simpa using hi) clean
  unfold PaidList cost smoothGcd at p
  unfold whole at prim
  rw [prim, smooth_one, one_mul, Finset.card_univ, Fintype.card_fin, ← Nat.mul_assoc] at p
  exact p

theorem FinRelation.both (r : FinRelation K A) (pk : 0 < K) (pa : 0 < A)
    (budget : costFactor A * (2*A) ≤ K) :
    FewTermBound ∧ CollatzLib.CycleShape.FiveRuns.FourTermBound :=
  let c := r.cancellation pk pa budget
  ⟨c.fewTermBound pk, c.fourTermBound pk⟩

end Seat5Subspace
#print axioms Seat5Subspace.paid_or_relation
#print axioms Seat5Subspace.FinRelation.paid
#print axioms Seat5Subspace.FinRelation.cancellation
#print axioms Seat5Subspace.FinRelation.both
