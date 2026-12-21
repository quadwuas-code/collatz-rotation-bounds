import CollatzLib.OddProduct
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CollatzLib.CycleShape
open Collatz
open scoped BigOperators

/-- At most one odd integer coprime to 3 can occupy a given quotient slot x/3. -/
private theorem slot_count (s : Finset ℕ) (X B : ℕ) (hX : 3*(B+1) ≤ X)
    (hs : ∀ x∈s, 3*(B+1) ≤ x ∧ x%2=1 ∧ x%3≠0 ∧ x≤X) :
    s.card + B ≤ X/3 := by
  have hmap : Set.MapsTo (fun x : ℕ => x/3-(B+1)) (s : Set ℕ) (Finset.range (X/3-B) : Set ℕ) := by
    intro x hx
    obtain ⟨hl,_,_,hu⟩ := hs x hx
    change x/3-(B+1) ∈ Finset.range _;rw [Finset.mem_range];omega
  have hinj : Set.InjOn (fun x : ℕ => x/3-(B+1)) (s : Set ℕ) := by
    intro x hx y hy he
    obtain ⟨hxl,hxo,hxr,_⟩ := hs x hx
    obtain ⟨hyl,hyo,hyr,_⟩ := hs y hy
    dsimp at he;omega
  have hc := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Finset.card_range] at hc;omega

private theorem ninth_step {x K : ℕ} (hh : 9*(K+1) ≤ 3*x+1) :
    K*(3*x+1)^9 ≤ (K+1)*(3*x)^9 := by
  let v := (3*x+1)^9
  let u := (3*x+1)^8
  let w := (3*x)^9
  have hi : v ≤ w+9*u := pow_inc (3*x) 8
  have hm : (9*(K+1))*u ≤ v := calc
    _ ≤ (3*x+1)*u := Nat.mul_le_mul_right _ hh
    _ = v := by dsimp [u,v];ring
  have hc : (K+1)*v ≤ (K+1)*w+v := calc
    _ ≤ (K+1)*(w+9*u) := Nat.mul_le_mul_left _ hi
    _ = (K+1)*w + (9*(K+1))*u := by ring
    _ ≤ _ := Nat.add_le_add_left hm _
  change K*v ≤ (K+1)*w
  rw [Nat.add_mul,one_mul] at hc;omega

theorem sparse_prod_bound (s : Finset ℕ) (B : ℕ)
    (hs : ∀ x∈s, 3*(B+1)≤x ∧ x%2=1 ∧ x%3≠0) :
    B * (∏ x∈s, (3*x+1)^9) ≤ (s.card+B) * (∏ x∈s, (3*x)^9) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert x s hm ih =>
    have hn : x ∉ s := fun h => (Nat.lt_irrefl _) (hm x h)
    have hx := hs x (Finset.mem_insert_self _ _)
    have ht := ih (fun y hy => hs y (Finset.mem_insert_of_mem hy))
    have hc := slot_count (insert x s) x B hx.1 (by
      intro y hy; obtain ⟨l,o,r⟩ := hs y hy
      refine ⟨l,o,r,?_⟩
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact le_rfl
      · exact (hm y hy).le)
    rw [Finset.card_insert_of_notMem hn] at hc
    have hstep := ninth_step (x := x) (K := s.card+B) (by omega)
    simp only [Finset.prod_insert hn, Finset.card_insert_of_notMem hn]
    calc
      _ = (3*x+1)^9 * (B*(∏ y∈s,(3*y+1)^9)) := by ring
      _ ≤ (3*x+1)^9 * ((s.card+B)*(∏ y∈s,(3*y)^9)) := Nat.mul_le_mul_left _ ht
      _ = ((s.card+B)*(3*x+1)^9)*(∏ y∈s,(3*y)^9) := by ring
      _ ≤ ((s.card+B+1)*(3*x)^9)*(∏ y∈s,(3*y)^9) := Nat.mul_le_mul_right _ hstep
      _ = _ := by ring

private theorem prod_three_mul (l : List ℕ) : (l.map fun x => 3*x).prod = 3^l.length*l.prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,pow_succ];ring

/-- For a FIRST return, density of available odd values (odd and not divisible
by three) turns the usual exponential-in-a relative-gap upper bound into a
polynomial: B*(2^b)^9 ≤ (a+B)*(3^a)^9. B may grow with the cycle minimum. -/
theorem first_return_ninth_bound {n k B : ℕ} (hn : 0<n) (hk : 0<k) (hc : iterate k n=n)
    (hfirst : ∀ s, 0<s → s<k → iterate s n≠n)
    (hmin : ∀ i<k, 3*(B+1)≤iterate i n) :
    B*(2^halves (trace k n))^9 ≤ (oddSteps (trace k n)+B)*(3^oddSteps (trace k n))^9 := by
  let l := oddValues k n
  have hnd : l.Nodup := oddValues_nodup k n (fun _ hi _ hj he => no_early_repetition hc hfirst hi hj he)
  have hlen : l.length = oddSteps (trace k n) := oddValues_length k n
  have hp : 0<l.prod := by
    have posprod (z : List ℕ) (hh : ∀ x∈z, 0<x) : 0<z.prod := by
      induction z with
      | nil => decide
      | cons x z ih =>
        simp only [List.prod_cons]; apply Nat.mul_pos (hh x (by simp))
        exact ih (fun y hy => hh y (by simp [hy]))
    apply posprod
    intro x hx
    obtain ⟨i,hi,he,_⟩ := oddValues_mem hx
    rw [←he];exact iter_pos _ hn
  have hs := sparse_prod_bound l.toFinset B (by
    intro x hx
    obtain ⟨i,hi,he,ho⟩ := oddValues_mem (List.mem_toFinset.mp hx)
    have hr : iterate k (iterate i n) = iterate i n := by rw [←iter_add,Nat.add_comm,iter_add,hc]
    have h3 := cycle_avoids_three (iter_pos i hn) hk hr
    rw [←he];exact ⟨hmin i hi,he ▸ ho,by omega⟩)
  rw [Finset.prod_pow, Finset.prod_pow, List.prod_toFinset _ hnd, List.prod_toFinset _ hnd,
      List.toFinset_card_of_nodup hnd, prod_three_mul, hlen] at hs
  have he : 2^halves (trace k n)*l.prod=(l.map fun x => 3*x+1).prod := cycle_product hn hc
  rw [←he,mul_pow,mul_pow] at hs
  apply (Nat.mul_le_mul_right_iff (Nat.pow_pos (n := 9) hp)).mp
  calc
    _ = B*((2^halves (trace k n))^9*l.prod^9) := by ring
    _ ≤ _ := hs
    _ = _ := by ring


theorem exists_first_return {n k : ℕ} (hk : 0<k) (hc : iterate k n=n) :
    ∃ q, 0<q ∧ iterate q n=n ∧ ∀ s, 0<s → s<q → iterate s n≠n := by
  let h : ∃ s : ℕ, 0<s ∧ iterate s n=n := ⟨k,hk,hc⟩
  have ⟨hpos,hper⟩ := Nat.find_spec h
  exact ⟨Nat.find h,hpos,hper,fun s hs hlt he => Nat.find_min h hlt ⟨hs,he⟩⟩
end CollatzLib.CycleShape
