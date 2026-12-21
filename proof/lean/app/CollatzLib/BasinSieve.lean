import CollatzLib.AcceleratedMass
namespace CollatzLib.CycleShape
open Collatz

/-- Proof-carrying binary cylinder sieve. In a cylinder n=r+m*q its
current iterate is y+p*q. A successful leaf shows an entire cylinder
falls strictly below its starting point, or has no starts in [2,X). -/
def basinTree (X : ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ→Bool
  | 0,_,_,_,_ => false
  | fuel+1,r,m,y,p =>
    if X≤r then true
    else if X≤m ∧ r<2 then true
    else if y<r ∧ (p≤m ∨ X≤r+m) then true
    else if r<2 ∧ y+p<r+m ∧ p≤m then true
    else basinTree X fuel r (2*m) (shortStep y) (3^shortOdd y*p) &&
      basinTree X fuel (r+m) (2*m) (shortStep (y+p)) (3^shortOdd (y+p)*p)

theorem basinTree_sound {X fuel r m y p : ℕ} (ok : basinTree X fuel r m y p=true)
    (t : ℕ) (aff : ∀q,shortIter t (r+m*q)=y+p*q) :
    ∀q,2≤r+m*q → r+m*q<X → ∃j,shortIter j (r+m*q)<r+m*q := by
  induction fuel generalizing r m y p t with
  | zero => contradiction
  | succ f ih =>
    rw [basinTree] at ok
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

theorem short_is_raw (k n : ℕ) : ∃j,iterate j n=shortIter k n := by
  induction k generalizing n with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨j,eq⟩:=ih (shortStep n)
    by_cases even : n%2=0
    · refine ⟨j+1,?_⟩
      change iterate j (step n)=shortIter k (shortStep n)
      simpa [step,shortStep,even] using eq
    · have e : step n%2=0 := by simp [step,even];omega
      have sh : step (step n)=shortStep n := by rw [step,if_pos e];simp [shortStep,step,even]
      exact ⟨j+2,by change iterate j (step (step n))=shortIter k (shortStep n);rw [sh,eq]⟩

theorem basinTree_basin {X fuel : ℕ} (ok : basinTree X fuel 0 1 0 1=true) :
    ∀n,0<n → n<X → ∃k,iterate k n=1 := by
  have cert:=basinTree_sound ok 0 (by intro q;simp [shortIter])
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
namespace CollatzLib.CycleShape
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem basin4096_certificate : basinTree 4096 160 0 1 0 1=true := by decide
theorem basin4096 {n : ℕ} (pos : 0<n) (small : n<4096) : ∃j,Collatz.iterate j n=1 :=
  basinTree_basin basin4096_certificate n pos small
end CollatzLib.CycleShape
