import CollatzLib.WindowGate
import CollatzLib.CheckedGrid
namespace CollatzLib.CycleShape

/-- Compute the binomial through factorial division; avoids exponential
unfolding of Pascal recursion in a numerical certificate. -/
def fastBinom (m d : ℕ) := if d≤m then m.factorial/(d.factorial*(m-d).factorial) else 0

theorem fastBinom_eq (m d : ℕ) : fastBinom m d=m.choose d := by
  unfold fastBinom;split
  · rename_i dm
    have h:=Nat.choose_mul_factorial_mul_factorial dm
    rw [Nat.mul_assoc] at h;rw [←h,Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))]
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

def coverQ (L X m : ℕ) := (X-L+(2^(m+1)-1))/2^(m+1)
theorem coverQ_spec (L X m : ℕ) : X≤L+2^(m+1)*coverQ L X m := by
  let M:=2^(m+1)
  have pos:0<M:=Nat.two_pow_pos _
  have r:=Nat.mod_lt (X-L+(M-1)) pos
  have d:=Nat.mod_add_div (X-L+(M-1)) M
  change X≤L+M*((X-L+(M-1))/M)
  omega

def windowPrice (L X m d z : ℕ) :=
  (coverQ L X m-coverQ L X m/3)*tailEstimate m z d (fastBinom m d)

def windowHeight (X Y m d : ℕ) : Bool :=
  decide (2^d*3^d*X+3^d*2^(m+1)≤2^d*2^(m+1)*Y)

theorem auto_window {L X Y m d z : ℕ} (ck:windowHeight X Y m d=true) :
    BadQuota L X Y d (windowPrice L X m d z) := by
  apply (BadQuota.window (coverQ_spec L X m) (of_decide_eq_true ck)).weaken
  unfold windowPrice;rw [fastBinom_eq]
  exact Nat.mul_le_mul_left _ (tailEstimate_upper m z d)

def bundlePrice (d z : ℕ) : ℕ→ℕ→ℕ→ℕ
  | 0,X,m => windowPrice 0 X m d z
  | J+1,X,m => bundlePrice d z J (X/2) (m-1)+windowPrice (X/2) X m d z

def bundleValid (Y d : ℕ) : ℕ→ℕ→ℕ→Bool
  | 0,X,m => windowHeight X Y m d
  | J+1,X,m => bundleValid Y d J (X/2) (m-1) && windowHeight X Y m d

theorem bundle_cert (Y d z J X m : ℕ) (ok:bundleValid Y d J X m=true) :
    BadQuota 0 X Y d (bundlePrice d z J X m) := by
  induction J generalizing X m with
  | zero => exact auto_window ok
  | succ j ih =>
    obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp ok
    exact (ih _ _ l).merge (auto_window r)

def bundleCheck (P Y U X m d J z oldCap oldScore newCap newScore : ℕ) : Bool :=
  bundleValid Y d J X m && decide (0<P ∧ 0<U ∧ U≤X ∧ oldCap+bundlePrice d z J X m≤newCap ∧
    oldScore≤newScore ∧ P*newCap*(X-U)≤(newScore-oldScore)*U*X)

theorem checked_bundle {P Y U X m d J z oldCap oldScore newCap newScore : ℕ}
    (priorC : OddCensus Y oldCap) (priorS : GridScore P U oldScore)
    (ck : bundleCheck P Y U X m d J z oldCap oldScore newCap newScore=true) :
    OddCensus X newCap ∧ GridScore P X newScore := by
  obtain ⟨valid,rest⟩:=Bool.and_eq_true_iff.mp ck
  obtain ⟨pp,up,ux,cap,score,bd⟩:=of_decide_eq_true rest
  have zc:OddCensus X newCap:=(priorC.transfer (bundle_cert _ _ _ _ _ _ valid)).weaken cap
  refine ⟨zc,?_⟩;have h:=GridScore.advance pp up ux priorS zc bd
  rwa [Nat.add_sub_of_le score] at h
end CollatzLib.CycleShape
