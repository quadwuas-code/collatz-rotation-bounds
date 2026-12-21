import CollatzLib.AcceleratedMass
namespace CollatzLib.CycleShape

private theorem odd_three_pow (a : ℕ) : (3^a)%2=1 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [pow_succ,Nat.mul_mod,ih]

private theorem pair_eval (f : ℕ→ℕ) (t n : ℕ) :
    f (shortCount (t+1) n)+f (shortCount (t+1) (n+2^t))=
      f (shortCount t n)+f (shortCount t n+1) := by
  obtain ⟨c,s⟩:=short_shift t n 1;simp only [mul_one] at c s
  rw [(short_add t 1 n).2,(short_add t 1 (n+2^t)).2,c,s]
  simp only [shortCount,add_zero,shortOdd]
  rw [Nat.add_mod (shortIter t n) (3^shortCount t n),odd_three_pow]
  have h:shortIter t n%2=0 ∨ shortIter t n%2=1 := by omega
  rcases h with h|h <;> simp [h,Nat.add_comm]

def oddMass (t : ℕ) (f : ℕ→ℕ) := ∑n∈Finset.range (2^t),if n%2=1 then f (shortCount t n) else 0

theorem oddMass_succ (t : ℕ) (hp : 0<t) (f : ℕ→ℕ) :
    oddMass (t+1) f=oddMass t (fun x=>f x+f (x+1)) := by
  have even:(2^t)%2=0 := by
    have e:t=t-1+1:=by omega
    calc _ = (2^(t-1)*2)%2 := by rw [←pow_succ,←e]
         _ = _ := by simp
  unfold oddMass
  rw [show 2^(t+1)=2^t+2^t by rw [pow_succ];omega,Finset.sum_range_add,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  have par : (2^t+i)%2=i%2 := by rw [Nat.add_mod,even,zero_add,Nat.mod_mod]
  rw [par];by_cases o:i%2=1
  · simpa [o,Nat.add_comm (2^t) i] using pair_eval f t i
  · simp [o]

def chooseFold (t : ℕ) (f : ℕ→ℕ) := ∑j∈Finset.range (t+1),t.choose j*f j

private theorem chooseFold_step (t : ℕ) (f : ℕ→ℕ) :
    chooseFold (t+1) f=chooseFold t (fun j=>f j+f (j+1)) := by
  unfold chooseFold
  rw [Finset.sum_range_succ' (fun j=>(t+1).choose j*f j) (t+1)]
  simp only [Nat.choose_succ_succ,Nat.add_mul,Finset.sum_add_distrib,show (t+1).choose 0=1 by simp,one_mul,
    Nat.mul_add]
  have sh : (∑j∈Finset.range (t+1),t.choose (j+1)*f (j+1))+f 0=
      ∑j∈Finset.range (t+1),t.choose j*f j := by
    have a:=Finset.sum_range_succ' (fun j=>t.choose j*f j) (t+1)
    have b:=Finset.sum_range_succ (fun j=>t.choose j*f j) (t+1)
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self t),zero_mul,add_zero] at b
    rw [b] at a;simpa using a.symm
  simp only [Nat.succ_eq_add_one] at *
  omega

/-- Exact binomial symbol counts inside a whole binary residue block,
restricted to odd starts (so the first symbol is already one). -/
theorem oddMass_formula (t : ℕ) (f : ℕ→ℕ) :
    oddMass (t+1) f=chooseFold t (fun j=>f (j+1)) := by
  induction t generalizing f with
  | zero => simp [oddMass,chooseFold,shortCount,shortOdd,Finset.sum_range_succ]
  | succ t ih =>
    rw [oddMass_succ _ (by omega),ih,chooseFold_step]

def badWordCount (t d : ℕ) := chooseFold t (fun j=>if d<j+1 then 1 else 0)

theorem badWord_card (t d : ℕ) : ((Finset.range (2^(t+1))).filter
    (fun n=>n%2=1 ∧ d<shortCount (t+1) n)).card=badWordCount t d := by
  have h:=oddMass_formula t (fun j=>if d<j then 1 else 0)
  dsimp only [oddMass] at h
  rw [Finset.card_filter]
  exact (Finset.sum_congr rfl (fun n _=>by by_cases a:n%2=1 <;> simp [a])).trans h

end CollatzLib.CycleShape
