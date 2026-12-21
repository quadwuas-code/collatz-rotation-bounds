import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic
namespace CollatzLib.CycleShape.Pole

/-- The integral clearing factor. A prime-power newly crossing the
halfway point creates a carry in the central binomial coefficient. -/
theorem lcmUpto_split {n h k:ℕ} (hp:0< h) (dec:h+k=n) (kh:k ≤ h) :
    n.lcmUpto ∣ h.lcmUpto*n.choose k:=by
  have kn:k ≤ n:=by omega
  have cp:0< n.choose k:=Nat.choose_pos kn
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _) (Nat.mul_pos (Nat.lcmUpto_pos _) cp).ne').mp
  intro p pr
  rw [Nat.factorization_mul (Nat.lcmUpto_ne_zero _) cp.ne',Finsupp.add_apply,
    Nat.factorization_lcmUpto _ pr,Nat.factorization_lcmUpto _ pr]
  let j:=Nat.log p n
  have np:0< n:=by omega
  have jl:p^j ≤ n:=(Nat.le_log_iff_pow_le pr.one_lt np.ne').mp le_rfl
  change j ≤ Nat.log p h+(n.choose k).factorization p
  by_cases low:p^j ≤ h
  · have z:j ≤ Nat.log p h:=(Nat.le_log_iff_pow_le pr.one_lt hp.ne').mpr low;omega
  have high:h< p^j:=by omega
  have upper:j ≤ Nat.log p h+1:=by
    have z:=Nat.lt_pow_succ_log_self pr.one_lt h
    change h < p^(Nat.log p h+1) at z
    have w:n< p^(Nat.log p h+1+1):=by
      rw [pow_succ];have v:=Nat.mul_le_mul_left (p^(Nat.log p h+1)) pr.two_le
      omega
    exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow pr.one_lt np.ne').mpr w)
  have jp:0< j:=by
    by_contra! z
    have e:j=0:=by omega
    rw [e,pow_zero] at high
    omega
  have plus:0< (n.choose k).factorization p:=by
    rw [Nat.factorization_choose pr kn (b:=j+1) (by change j< j+1;omega)]
    apply Finset.card_pos.mpr;refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩⟩
    rw [show n-k=h by omega,Nat.mod_eq_of_lt (by omega:k< p^j),Nat.mod_eq_of_lt high]
    omega
  omega

private theorem choose_odd_cap (k:ℕ):(2*k+1).choose k ≤ 2^(2*k):=by
  let n:=2*k+1
  have eq:n.choose k=n.choose (k+1):=by
    have z:=Nat.choose_symm (n:=n) (k:=k) (by dsimp [n];omega)
    rw [show n-k=k+1 by dsimp [n];omega] at z;exact z.symm
  have sub:({k,k+1}:Finset ℕ)⊆Finset.range (n+1):=by
    intro i hi;simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    apply Finset.mem_range.mpr;dsimp [n];omega
  have a:=Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i=>n.choose i) sub (by intros;omega)
  rw [Finset.sum_insert (by simp),Finset.sum_singleton,Nat.sum_range_choose] at a
  rw [←eq] at a
  change (2*k+1).choose k+(2*k+1).choose k ≤ 2^(2*k+1) at a
  rw [pow_succ] at a;omega

theorem lcmUpto_four_bound (n:ℕ):n.lcmUpto ≤ 4^n:=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    by_cases small:n ≤ 1
    · interval_cases n <;> decide
    let h:=(n+1)/2;let k:=n/2
    have hp:0< h:=by dsimp [h];omega
    have dec:h+k=n:=by dsimp [h,k];omega
    have kh:k ≤ h:=by dsimp [h,k];omega
    have d:=Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos h) (Nat.choose_pos (show k ≤ n by omega))) (lcmUpto_split hp dec kh)
    have l:=ih h (by dsimp [h];omega)
    apply d.trans
    by_cases equal:k=h
    · have u:n.choose k ≤ 2^n:=by
        rw [←Nat.sum_range_choose];exact Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr (by omega:k< n+1))
      apply (Nat.mul_le_mul l u).trans_eq
      have eq:n=h+h:=by omega
      have z:(2:ℕ)^n=4^h:=by rw [show n=2*h by omega,pow_mul];rfl
      rw [z,←pow_add,←eq]
    · have nk:n=2*k+1:=by dsimp [h,k] at *;omega
      have u:n.choose k ≤ 2^(2*k):=by rw [nk];exact choose_odd_cap k
      have z:=Nat.mul_le_mul l u
      rw [pow_mul (2:ℕ) 2 k,show (2:ℕ)^2=4 by decide,←pow_add,dec] at z
      exact z
end CollatzLib.CycleShape.Pole
