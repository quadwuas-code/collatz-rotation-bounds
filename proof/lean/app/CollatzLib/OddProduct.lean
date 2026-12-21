import CollatzLib.RotationSwap

namespace CollatzLib.CycleShape
open Collatz

def oddValues : ℕ → ℕ → List ℕ
  | 0,_ => []
  | k+1,n => if n%2=0 then oddValues k (step n) else n::oddValues k (step n)

theorem oddValues_length (k n : ℕ) : (oddValues k n).length = oddSteps (trace k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => by_cases e : n%2=0 <;> simp [oddValues,trace,e,oddSteps,ih]

theorem oddValues_mem {k n v : ℕ} (h : v ∈ oddValues k n) :
    ∃ i < k, iterate i n = v ∧ v%2=1 := by
  induction k generalizing n with
  | zero => simp [oddValues] at h
  | succ k ih =>
    by_cases e : n%2=0
    · simp only [oddValues,e,ite_true] at h
      obtain ⟨i,hi,hit,hodd⟩ := ih h
      exact ⟨i+1,by omega,hit,hodd⟩
    · simp only [oddValues,e,ite_false,List.mem_cons] at h
      rcases h with rfl|h
      · exact ⟨0,by omega,rfl,by omega⟩
      · obtain ⟨i,hi,hit,hodd⟩ := ih h
        exact ⟨i+1,by omega,hit,hodd⟩

theorem path_product (k n : ℕ) :
    2^halves (trace k n)*iterate k n*(oddValues k n).prod =
      n*((oddValues k n).map fun x => 3*x+1).prod := by
  induction k generalizing n with
  | zero => simp [oddValues,trace,halves,iterate]
  | succ k ih =>
    have hi := ih (step n)
    by_cases e : n%2=0
    · simp only [trace,e,ite_true,halves,oddValues,iterate,pow_succ]
      have he : 2*step n=n := by simp only [step,e,ite_true];omega
      calc
        _ = 2*(2^halves (trace k (step n))*iterate k (step n)*(oddValues k (step n)).prod) := by ring
        _ = (2*step n)*((oddValues k (step n)).map fun x => 3*x+1).prod := by rw [hi];ring
        _ = _ := by rw [he]
    · simp only [trace,e,ite_false,halves,oddValues,iterate,List.map_cons,List.prod_cons]
      have he : step n=3*n+1 := by simp [step,e]
      calc
        _ = n*(2^halves (trace k (step n))*iterate k (step n)*(oddValues k (step n)).prod) := by ring
        _ = n*((3*n+1)*((oddValues k (step n)).map fun x => 3*x+1).prod) := by
          rw [hi];nth_rw 1 [← he]

theorem cycle_product {n k : ℕ} (hn : 0<n) (hc : iterate k n=n) :
    2^halves (trace k n)*(oddValues k n).prod =
      ((oddValues k n).map fun x => 3*x+1).prod := by
  have h := path_product k n
  rw [hc] at h
  apply Nat.eq_of_mul_eq_mul_left hn
  calc
    _ = 2^halves (trace k n)*n*(oddValues k n).prod := by ring
    _ = _ := h

theorem offset_avoids_three (t : List Bool) (ha : 0 < oddSteps t) : ¬ 3 ∣ offset t := by
  induction t with
  | nil => simp [oddSteps] at ha
  | cons c t ih =>
    cases c with
    | false =>
      simp only [oddSteps] at ha
      rw [offset_even, Nat.prime_three.dvd_mul]
      simp [ih ha]
    | true =>
      simp only [offset_odd]
      by_cases hh : oddSteps t=0
      · have hz : offset t=0 := by have h := (offset_pos_iff t).mp;omega
        rw [hh,hz]; decide
      · have hd : 3 ∣ 3^oddSteps t := by
          obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero hh
          rw [hz,pow_succ];exact dvd_mul_left _ _
        rw [← Nat.dvd_add_iff_right hd]
        exact ih (by omega)

theorem cycle_avoids_three {n k : ℕ} (hn : 0<n) (hk : 0<k) (hc : iterate k n=n) : ¬3∣n := by
  intro hd
  have hh := dvd_mul_of_dvd_left hd (2^halves (trace k n)-3^oddSteps (trace k n))
  rw [cycle_eq hc] at hh
  exact offset_avoids_three _ (cycle_has_odd hn hk hc) hh

theorem no_early_repetition {n k : ℕ} (hc : iterate k n=n)
    (hfirst : ∀ s, 0<s → s<k → iterate s n≠n) {i j : ℕ} (hi:i<k) (hj:j<k)
    (he : iterate i n=iterate j n) : i=j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi he.symm (by omega)).symm
  by_contra! hne
  have hg : iterate (i+(k-j)) n = n := by
    rw [iter_add,he,←iter_add,Nat.add_sub_of_le hj.le,hc]
  exact hfirst _ (by omega) (by omega) hg

theorem oddValues_nodup (k n : ℕ)
    (hinj : ∀ i<k, ∀ j<k, iterate i n=iterate j n → i=j) : (oddValues k n).Nodup := by
  induction k generalizing n with
  | zero => simp [oddValues]
  | succ k ih =>
    have ht := ih (step n) (by
      intro i hi j hj he
      have := hinj (i+1) (by omega) (j+1) (by omega) he
      omega)
    by_cases e : n%2=0
    · simpa only [oddValues,e,ite_true] using ht
    · simp only [oddValues,e,ite_false,List.nodup_cons]
      refine ⟨?_,ht⟩
      intro hv
      obtain ⟨i,hi,he,_⟩ := oddValues_mem hv
      have := hinj (i+1) (by omega) 0 (by omega) he
      omega

end CollatzLib.CycleShape
