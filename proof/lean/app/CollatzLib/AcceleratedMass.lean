import CollatzLib.AnchorRows
import Mathlib.Algebra.BigOperators.Intervals
namespace CollatzLib.CycleShape
open Collatz

def shortStep (n : ℕ) := if n%2=0 then n/2 else (3*n+1)/2
def shortOdd (n : ℕ) := if n%2=0 then 0 else 1
def shortIter : ℕ→ℕ→ℕ
  | 0,n => n
  | t+1,n => shortIter t (shortStep n)
def shortCount : ℕ→ℕ→ℕ
  | 0,_ => 0
  | t+1,n => shortOdd n + shortCount t (shortStep n)

theorem short_add (i j n : ℕ) : shortIter (i+j) n=shortIter j (shortIter i n) ∧
    shortCount (i+j) n=shortCount i n+shortCount j (shortIter i n) := by
  induction i generalizing n with
  | zero => simp [shortIter,shortCount]
  | succ i ih =>
    obtain ⟨l,r⟩:=ih (shortStep n)
    simp only [Nat.succ_add,shortIter,shortCount,l,r,Nat.add_assoc, and_self]

theorem shortCount_le (t n : ℕ) : shortCount t n≤t := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    have h:=ih (shortStep n)
    unfold shortCount shortOdd;split <;> omega

private theorem short_step_shift (n k : ℕ) :
    shortOdd (n+2*k)=shortOdd n ∧
      shortStep (n+2*k)=shortStep n+3^(shortOdd n)*k := by
  by_cases e : n%2=0
  · simp [shortOdd,shortStep,Nat.add_mod,e];omega
  · have o:n%2=1 := by omega
    simp [shortOdd,shortStep,Nat.add_mod,e,o];omega

theorem short_shift (t n k : ℕ) :
    shortCount t (n+2^t*k)=shortCount t n ∧
    shortIter t (n+2^t*k)=shortIter t n+3^(shortCount t n)*k := by
  induction t generalizing n k with
  | zero => simp [shortCount,shortIter]
  | succ t ih =>
    have ex : 2^(t+1)*k=2*(2^t*k) := by rw [pow_succ];ring
    have ⟨o,s⟩:=short_step_shift n (2^t*k)
    have h:=ih (shortStep n) (3^shortOdd n*k)
    have re : 3^shortOdd n*(2^t*k)=2^t*(3^shortOdd n*k) := by ring
    rw [ex];simp only [shortCount,shortIter,o,s,re,h.1,h.2,pow_add]
    ring_nf;trivial

private theorem mass_three_odd (a : ℕ) : (3^a)%2=1 := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ,Nat.mul_mod,ih]

private theorem mass_pair (t n : ℕ) :
    2^shortCount (t+1) n+2^shortCount (t+1) (n+2^t)=3*2^shortCount t n := by
  obtain ⟨c,s⟩:=short_shift t n 1
  simp only [mul_one] at c s
  rw [(short_add t 1 n).2,(short_add t 1 (n+2^t)).2,c,s]
  simp only [shortCount,add_zero,pow_add,shortOdd]
  rw [Nat.add_mod (shortIter t n) (3^shortCount t n),mass_three_odd]
  have h:shortIter t n%2=0 ∨ shortIter t n%2=1 := by omega
  rcases h with h|h <;> simp [h] <;> ring

/-- Exact exponential moment on every consecutive full binary block. -/
theorem short_moment (t s : ℕ) :
    ∑n∈Finset.range (2^t),2^shortCount t (s+n)=3^t := by
  induction t with
  | zero => simp [shortCount]
  | succ t ih =>
    rw [show 2^(t+1)=2^t+2^t by rw [pow_succ];omega,Finset.sum_range_add]
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑n∈Finset.range (2^t),3*2^shortCount t (s+n) := by
        apply Finset.sum_congr rfl;intro i _
        rw [show s+(2^t+i)=s+i+2^t by omega,mass_pair]
      _ = _ := by rw [←Finset.mul_sum,ih,pow_succ];ring

theorem short_moment_many (t q : ℕ) :
    ∑n∈Finset.range (2^t*q),2^shortCount t n=q*3^t := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih,short_moment,Nat.succ_mul]

/-- Uniform finite-horizon magnitude bound with a sublinear affine
error when the binary observation length is the bit length of the box. -/
theorem short_height (t n : ℕ) :
    2^t*(shortIter t n+1)≤3^shortCount t n*n+3^t := by
  induction t generalizing n with
  | zero => simp [shortIter,shortCount]
  | succ t ih =>
    let x:=shortStep n
    let a:=shortCount t x
    have h:=ih x
    change 2^t*(shortIter t x+1)≤3^a*x+3^t at h
    have l:=Nat.pow_le_pow_right (by decide : 0<3) (shortCount_le t x)
    change 3^a≤3^t at l
    change 2^(t+1)*(shortIter t x+1)≤3^(shortOdd n+a)*n+3^(t+1)
    calc
      _ = 2*(2^t*(shortIter t x+1)) := by rw [pow_succ];ring
      _ ≤ 2*(3^a*x+3^t) := Nat.mul_le_mul_left _ h
      _ = 3^a*(2*x)+2*3^t := by ring
      _ ≤ _ := by
        by_cases even : n%2=0
        · have e : 2*x=n := by simp [x,shortStep,even];omega
          rw [e];simp only [shortOdd,even,ite_true,zero_add,pow_succ];omega
        · have e : 2*x=3*n+1 := by simp [x,shortStep,even];omega
          rw [e];simp only [shortOdd,even,ite_false,pow_add,pow_one,pow_succ,pow_zero,one_mul]
          nlinarith only [l]
end CollatzLib.CycleShape
