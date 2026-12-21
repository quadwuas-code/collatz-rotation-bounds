import CollatzLib.OddMismatchMass
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Function.Iterate

/- Independent specification. No change to the supplied declarations. -/
namespace Referee

def C (n : ℕ) : ℕ := if n % 2 = 1 then 3*n+1 else n/2
def a (m k : ℕ) := ∑ i ∈ Finset.range k, C^[i] m % 2
def e (x : ℕ) := Nat.findGreatest (fun r : ℕ => 2^r ∣ 3*x+1) (3*x+1)
def nextOdd (x : ℕ) := (3*x+1)/2^(e x)
def d (m n j : ℕ) :=
  ((Finset.range n).filter (fun i =>
    e (nextOdd^[i] m) ≠ e (nextOdd^[(i+j)%n] m))).card

theorem largest (x i : ℕ) (h : 2^i ∣ 3*x+1) : i ≤ e x := by
  have h1 : i < 2^i := Nat.lt_two_pow_self
  have h2 := Nat.le_of_dvd (show 0 < 3*x+1 by omega) h
  exact Nat.le_findGreatest (P := fun r : ℕ => 2^r ∣ 3*x+1) (h1.le.trans h2) h

theorem divides (x : ℕ) : 2^e x ∣ 3*x+1 := by
  exact Nat.findGreatest_spec (P := fun r : ℕ => 2^r ∣ 3*x+1)
    (Nat.zero_le (3*x+1)) (by simp)

open Collatz CollatzLib.CycleShape CollatzLib.CycleShape.ValuationDistance

theorem ordinary (m i : ℕ) : C^[i] m = iterate i m := by
  have eq : C = step := by
    funext n
    unfold C step
    split_ifs <;> omega
  rw [eq]
  induction i generalizing m with
  | zero => rfl
  | succ i ih => exact ih (step m)

theorem count (m k : ℕ) : a m k = oddSteps (trace k m) := by
  unfold a
  simp_rw [ordinary]
  induction k generalizing m with
  | zero => simp [trace,oddSteps]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [iterate, ih, trace]
    by_cases h : m%2 = 0
    · simp [h,oddSteps]
    · have ho : m%2=1 := by omega
      simp [ho,oddSteps]

theorem valuation (x : ℕ) : e x = hopExp x := by
  obtain ⟨factor,odd⟩ := hop_factor x
  have low := largest x (hopExp x) ⟨hop x,factor⟩
  by_contra ne
  have lt : hopExp x + 1 ≤ e x := by omega
  obtain ⟨w,hw⟩ := (pow_dvd_pow 2 lt).trans (divides x)
  have twice : hop x = 2*w := by
    apply Nat.mul_left_cancel (Nat.two_pow_pos (hopExp x))
    rw [← factor,hw,pow_succ,Nat.mul_assoc]
  omega

theorem cofactor : nextOdd = hop := by
  funext x
  unfold nextOdd
  rw [valuation,(hop_factor x).1]
  exact Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)

theorem hop_index (m i : ℕ) : nextOdd^[i] m = hopIter i m := by
  rw [cofactor]
  induction i generalizing m with
  | zero => rfl
  | succ i ih => exact ih (hop m)

/- After t ordinary inputs, the current state is a power of two times the
   odd state indexed by the number of odd inputs already encountered. -/
theorem strip (m : ℕ) (odd : m%2=1) (t : ℕ) :
    ∃ r : ℕ, C^[t] m = 2^r * nextOdd^[a m t] m ∧ nextOdd^[a m t] m % 2 = 1 := by
  induction t with
  | zero => exact ⟨0,by simp [a],by simpa [a] using odd⟩
  | succ t ih =>
    obtain ⟨r,hr,ho⟩ := ih
    have ct : a m (t+1) = a m t + C^[t] m % 2 := Finset.sum_range_succ _ _
    rw [ct,Function.iterate_succ_apply']
    cases r with
    | zero =>
      simp only [pow_zero,one_mul] at hr
      rw [hr,ho,Function.iterate_succ_apply']
      generalize hx : nextOdd^[a m t] m = x at *
      refine ⟨hopExp x,?_,?_⟩
      · rw [C,ite_eq_left ho,cofactor]
        exact (hop_factor x).1
      · rw [cofactor]
        exact (hop_factor x).2
    | succ r =>
      have he : C^[t] m = 2*(2^r * nextOdd^[a m t] m) := by
        rw [hr,pow_succ]; ring
      have h0 : C^[t] m % 2 = 0 := by omega
      rw [h0,Nat.add_zero]
      exact ⟨r,by rw [C,ite_eq_right (by omega)]; omega,ho⟩

theorem close (m k : ℕ) (odd : m%2=1) (ret : C^[k] m=m) :
    nextOdd^[a m k] m=m := by
  obtain ⟨r,h,_⟩ := strip m odd k
  rw [ret] at h
  cases r with
  | zero => simpa using h.symm
  | succ r =>
    have he : m=2*(2^r * nextOdd^[a m k] m) := by
      calc
        _ = 2^(r+1) * nextOdd^[a m k] m := h
        _ = _ := by rw [pow_succ]; ring
    omega

theorem wrap {f : ℕ → ℕ} {n m : ℕ} (h : f^[n] m = m) (i : ℕ) :
    f^[i%n] m=f^[i] m := by
  have mul (u : ℕ) : f^[u*n] m=m := by
    induction u with
    | zero => simp
    | succ u ih => rw [Nat.succ_mul,Function.iterate_add_apply,h,ih]
  calc
    _ = f^[i%n] (f^[i/n*n] m) := by rw [mul]
    _ = f^[i] m := by rw [← Function.iterate_add_apply,Nat.mul_comm (i/n),Nat.mod_add_div]

theorem distance (m n j : ℕ) (h : nextOdd^[n] m = m) :
    d m n j = oddHamming n m (hopIter j m) := by
  have expand (s x y : ℕ) :
      oddHamming s x y = ∑ i ∈ Finset.range s,
        if e (nextOdd^[i] x) = e (nextOdd^[i] y) then 0 else 1 := by
    induction s generalizing x y with
    | zero => simp [oddHamming]
    | succ s ih =>
      rw [oddHamming,ih,Finset.sum_range_succ',Nat.add_comm]
      simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,cofactor,valuation]
  unfold d
  rw [expand,← hop_index,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  rw [wrap h,Function.iterate_add_apply]
  by_cases z : e (nextOdd^[i] m) = e (nextOdd^[i] (nextOdd^[j] m)) <;> simp [z]

end Referee
