import CollatzLib.Packing

namespace CollatzLib.CycleShape
open Collatz

/-- When several blocks have the same expansion and halving counts, their
boundary values are confined to a short interval. No assumption is made on
their order. -/
theorem block_diameter {g A V L H : ℕ} (hg : 0<g) (X : ℕ→ℕ) (hper : X g=X 0)
    (inj : ∀ i<g, ∀ j<g, X i=X j → i=j)
    (steps : ∀ i<g, A*X i+L ≤ V*X (i+1) ∧ V*X (i+1) ≤ A*X i+H) :
    (V-A)*(g-1) ≤ H-L := by
  have ne : (Finset.range g).Nonempty := ⟨0, Finset.mem_range.mpr hg⟩
  obtain ⟨lo,hlo,bot⟩ := Finset.exists_min_image (Finset.range g) X ne
  obtain ⟨hi,hhi,top⟩ := Finset.exists_max_image (Finset.range g) X ne
  have pred (j : ℕ) (hj : j<g) : ∃ i<g, X (i+1)=X j := by
    by_cases h : j=0
    · subst j; use g-1; exact ⟨by omega, by rwa [show g-1+1=g by omega]⟩
    · use j-1;exact ⟨by omega,by rw [show j-1+1=j by omega]⟩
  obtain ⟨p,hp,ep⟩ := pred lo (Finset.mem_range.mp hlo)
  obtain ⟨q,hq,eq⟩ := pred hi (Finset.mem_range.mp hhi)
  by_cases hgap : A≤V
  · have LL := (steps p hp).1
    have HH := (steps q hq).2
    rw [ep] at LL; rw [eq] at HH
    have al := Nat.mul_le_mul_left A (bot p (Finset.mem_range.mpr hp))
    have ah := Nat.mul_le_mul_left A (top q (Finset.mem_range.mpr hq))
    have vl := Nat.mul_le_mul_right (X lo) hgap
    have vh := Nat.mul_le_mul_right (X hi) hgap
    have low : L ≤ (V-A)*X lo := by rw [Nat.sub_mul];omega
    have high : (V-A)*X hi ≤ H := by rw [Nat.sub_mul];omega
    have hmap : Set.MapsTo (fun j : ℕ => X j-X lo) (Finset.range g : Set ℕ)
        (Finset.range (X hi-X lo+1) : Set ℕ) := by
      intro j hj
      have hb := bot j hj;have ht := top j hj
      change X j-X lo ∈ Finset.range _;rw [Finset.mem_range];omega
    have hinj : Set.InjOn (fun j : ℕ => X j-X lo) (Finset.range g : Set ℕ) := by
      intro i hi' j hj' he
      have hbi := bot i hi';have hbj := bot j hj'
      apply inj i (Finset.mem_range.mp hi') j (Finset.mem_range.mp hj')
      dsimp at he;omega
    have hcard := Finset.card_le_card_of_injOn _ hmap hinj
    simp only [Finset.card_range] at hcard
    calc
      _ ≤ (V-A)*(X hi-X lo) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [Nat.mul_sub];omega
  · rw [Nat.sub_eq_zero_of_le (by omega),zero_mul]; exact Nat.zero_le _

theorem uniform_block_cutoff {n g ell a b L H : ℕ} (hg : 0<g) (he : 0<ell)
    (hc : iterate (g*ell) n=n)
    (hf : ∀ s, 0<s → s<g*ell → iterate s n≠n)
    (shape : ∀ i<g,
        let w := trace ell (iterate (i*ell) n)
        oddSteps w=a ∧ halves w=b ∧ L≤offset w ∧ offset w≤H) :
    (2^b-3^a)*(g-1) ≤ H-L := by
  let X := fun i => iterate (i*ell) n
  apply block_diameter hg X
  · dsimp [X];simpa [iterate] using hc
  · intro i hi j hj hh
    have eij := no_early_repetition hc hf (Nat.mul_lt_mul_of_pos_right hi he)
      (Nat.mul_lt_mul_of_pos_right hj he) hh
    exact Nat.mul_right_cancel he eij
  · intro i hi
    obtain ⟨ha,hb,hL,hH⟩ := shape i hi
    have h := affine ell (X i)
    have hxt : iterate ell (X i) = X (i+1) := by
      dsimp [X]; rw [←iter_add,Nat.add_mul,one_mul]
    rw [hxt,ha,hb] at h
    change L ≤ offset (trace ell (X i)) at hL
    change offset (trace ell (X i)) ≤ H at hH
    constructor <;> omega
end CollatzLib.CycleShape
