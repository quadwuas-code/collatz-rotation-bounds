import CollatzLib.BasinSieve
namespace CollatzLib.CycleShape
open Collatz

def soloDrop : ℕ→ℕ→ℕ→Bool
  | 0,r,y => decide (y<r)
  | f+1,r,y => if y<r then true else soloDrop f r (shortStep y)

theorem soloDrop_sound {f r y : ℕ} (ok : soloDrop f r y=true) :
    ∃j,shortIter j y<r := by
  induction f generalizing y with
  | zero => exact ⟨0,of_decide_eq_true ok⟩
  | succ f ih =>
    rw [soloDrop] at ok
    split at ok
    · exact ⟨0,by assumption⟩
    · obtain ⟨j,small⟩:=ih ok;exact ⟨j+1,small⟩
def basinFast (X F : ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ→Bool
  | 0,_,_,_,_ => false
  | fuel+1,r,m,y,p =>
    if X≤r then true
    else if X≤m ∧ r<2 then true
    else if y<r ∧ (p≤m ∨ X≤r+m) then true
    else if r<2 ∧ y+p<r+m ∧ p≤m then true
    else if X≤r+m then decide (r<2) || soloDrop F r y
    else basinFast X F fuel r (2*m) (shortStep y) (3^shortOdd y*p) &&
      basinFast X F fuel (r+m) (2*m) (shortStep (y+p)) (3^shortOdd (y+p)*p)

theorem basinFast_sound {X F fuel r m y p : ℕ} (ok : basinFast X F fuel r m y p=true)
    (t : ℕ) (aff : ∀q,shortIter t (r+m*q)=y+p*q) :
    ∀q,2≤r+m*q → r+m*q<X → ∃j,shortIter j (r+m*q)<r+m*q := by
  induction fuel generalizing r m y p t with
  | zero => contradiction
  | succ f ih =>
    rw [basinFast] at ok
    split at ok
    · intro q _ hi;have a:=Nat.le_add_right r (m*q);omega
    split at ok
    · rename_i stop;intro q lo hi
      cases q with
      | zero => simp at lo;omega
      | succ q => rw [Nat.mul_succ] at hi;omega
    split at ok
    · rename_i stop;intro q _ hi
      refine ⟨t,?_⟩;rw [aff]
      rcases stop.2 with le|cut
      · exact Nat.add_lt_add_of_lt_of_le stop.1 (Nat.mul_le_mul_right q le)
      · cases q with
        | zero => simpa using stop.1
        | succ q => rw [Nat.mul_succ] at hi;omega
    split at ok
    · rename_i stop;intro q lo _
      refine ⟨t,?_⟩;rw [aff]
      cases q with
      | zero => simp at lo;omega
      | succ q =>
        have low:=Nat.mul_le_mul_right q stop.2.2
        have base:=stop.2.1
        rw [Nat.mul_succ,Nat.mul_succ];omega
    split at ok
    · rename_i singleton
      intro q lo hi
      cases q with
      | succ q => rw [Nat.mul_succ] at hi;omega
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero] at lo hi ⊢
        have notSmall : ¬r<2:=by omega
        simp only [notSmall,decide_false,Bool.false_or] at ok
        obtain ⟨s,drop⟩:=soloDrop_sound ok
        refine ⟨t+s,?_⟩;rw [(short_add ..).1]
        have at0:=aff 0
        simp only [Nat.mul_zero,Nat.add_zero] at at0
        rwa [at0]
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp ok
    have child (i q : ℕ) : shortIter (t+1) (r+i*m+(2*m)*q)=
        shortStep (y+i*p)+(3^shortOdd (y+i*p)*p)*q := by
      rw [(short_add ..).1,show r+i*m+(2*m)*q=r+m*(i+2*q) by ring,aff,
        show y+p*(i+2*q)=y+i*p+2^1*(p*q) by ring,(short_shift 1 (y+i*p) (p*q)).2]
      simp only [shortCount,shortIter,add_zero];ring
    intro q lo hi
    by_cases even : q%2=0
    · have e : q=2*(q/2):=by omega
      have eq:r+m*q=r+(2*m)*(q/2) := by nlinarith only [congrArg (fun z=>m*z) e]
      rw [eq] at lo hi ⊢
      exact ih left (t+1) (fun j=>by simpa using child 0 j) (q/2) lo hi
    · have e : q=1+2*(q/2):=by omega
      have eq:r+m*q=(r+m)+(2*m)*(q/2) := by nlinarith only [congrArg (fun z=>m*z) e]
      rw [eq] at lo hi ⊢
      exact ih right (t+1) (fun j=>by simpa using child 1 j) (q/2) lo hi

theorem basinFast_basin {X F fuel : ℕ} (ok : basinFast X F fuel 0 1 0 1=true) :
    ∀n,0<n → n<X → ∃k,iterate k n=1 := by
  have cert:=basinFast_sound ok 0 (by intro q;simp [shortIter])
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hp low
    by_cases one:n=1
    · exact ⟨0,one⟩
    · obtain ⟨j,drop⟩ : ∃j,shortIter j n<n := by
        have e:=cert n (by simp;omega) (by simpa using low);simpa using e
      obtain ⟨i,eq⟩:=short_is_raw j n
      rw [←eq] at drop
      obtain ⟨k,h⟩:=ih _ drop (iter_pos i hp) (by omega)
      exact ⟨i+k,by rw [iter_add,h]⟩

end CollatzLib.CycleShape
