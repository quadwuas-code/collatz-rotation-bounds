import CollatzLib.LanguageExcursion
namespace CollatzLib.CycleShape
open Collatz

/-- Hamming distance between synchronized shortcut parity prefixes. -/
def parityHamming:ℕ→ℕ→ℕ→ℕ
  | 0, _, _ => 0
  | B+1, x, y => (if shortOdd x=shortOdd y then 0 else 1)+parityHamming B (shortStep x) (shortStep y)

/-- Length of the leading agreement, truncated at B. -/
def leadingMatch:ℕ→ℕ→ℕ→ℕ
  | 0, _, _ => 0
  | B+1, x, y => if shortOdd x=shortOdd y then leadingMatch B (shortStep x) (shortStep y)+1 else 0

theorem parityHamming_append (s t x y:ℕ):parityHamming (s+t) x y=
    parityHamming s x y+parityHamming t (shortIter s x) (shortIter s y):=by
  induction s generalizing x y with
  | zero=>simp [parityHamming,shortIter]
  | succ s ih=>rw [Nat.succ_add];simp only [parityHamming,shortIter,ih,Nat.add_assoc]

private theorem lead_facts (B x y:ℕ):
    let L:=leadingMatch B x y
    L ≤ B ∧ windowWord L x=windowWord L y ∧
      (L< B → parityHamming B x y=1+parityHamming (B-(L+1)) (shortIter (L+1) x) (shortIter (L+1) y)):=by
  induction B generalizing x y with
  | zero=>simp [leadingMatch,windowWord]
  | succ b ih=>
    by_cases eq:shortOdd x=shortOdd y
    · obtain ⟨sm,w,f⟩:=ih (shortStep x) (shortStep y)
      let l:=leadingMatch b (shortStep x) (shortStep y)
      change l ≤ b at sm
      simp only [leadingMatch,if_pos eq]
      refine ⟨by omega,?_,?_⟩
      · simp only [windowWord,eq,w]
      · intro small
        have z:=f (by omega)
        change parityHamming (b+1) x y=1+parityHamming (b+1-(l+1+1)) (shortIter (l+1+1) x) (shortIter (l+1+1) y)
        rw [parityHamming,if_pos eq,Nat.zero_add,show b+1-(l+1+1)=b-(l+1) by omega]
        exact z
    · simp only [leadingMatch,if_neg eq,windowWord,zero_le,zero_add,Nat.zero_lt_succ,true_implies,true_and]
      simp [parityHamming,eq,shortIter]

private theorem one_size (x:ℕ):shortStep x+1 ≤ 2*(x+1):=by
  by_cases ev:x%2=0 <;> simp [shortStep,ev] <;> omega

private theorem after_budget {x h:ℕ}(cap:x+1 ≤ 2^h)(t:ℕ):shortIter t x+1 ≤ 2^(h+t):=by
  induction t with
  | zero=>simpa [shortIter] using cap
  | succ t ih=>
    rw [(short_add t 1 x).1]
    change shortStep (shortIter t x)+1 ≤ 2^(h+(t+1))
    have z:=Nat.mul_le_mul_left 2 ih
    rw [show h+(t+1)=(h+t)+1 by omega,pow_succ];exact (one_size _).trans (by simpa [Nat.mul_comm] using z)

private theorem match_bits {x y h L:ℕ}(ne:x≠y)(xc:x+1 ≤ 2^h)(yc:y+1 ≤ 2^h)
    (same:windowWord L x=windowWord L y):L< h:=by
  wlog xy:x ≤ y generalizing x y
  · exact this ne.symm yc xc same.symm (by omega)
  have d:2^L∣y-x:=(Nat.modEq_iff_dvd' xy).mp ((windowWord_eq_iff ..).mp same)
  have sm:=Nat.le_of_dvd (by omega) d
  exact (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp (by omega)

private theorem budget_by_d (d:ℕ):∀B x y h,(∀t,shortIter t x≠shortIter t y) →
    x+1 ≤ 2^h → y+1 ≤ 2^h → parityHamming B x y ≤ d →
    B+(h+1) ≤ (h+1)*2^(d+1):=by
  induction d with
  | zero=>
    intro B x y h sep cx cy dmg
    obtain ⟨ll,w,f⟩:=lead_facts B x y
    have z:=match_bits (sep 0) cx cy w
    by_cases done_:leadingMatch B x y=B
    · rw [done_] at z;omega
    · have v:=f (by omega);omega
  | succ d ih=>
    intro B x y h sep cx cy dmg
    let L:=leadingMatch B x y
    obtain ⟨ll,w,f⟩:=lead_facts B x y
    have small:L< h:=match_bits (sep 0) cx cy w
    by_cases end_:L=B
    · have pw:2 ≤ 2^(d+1+1):=Nat.le_trans (by decide:2 ≤ 2^1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have z:=Nat.mul_le_mul_left (h+1) pw;omega
    · have lb:L< B:=by change L ≤ B at ll;omega
      have u:=f lb
      let t:=L+1
      have more:parityHamming (B-t) (shortIter t x) (shortIter t y) ≤ d:=by
        change parityHamming B x y=1+parityHamming (B-t) (shortIter t x) (shortIter t y) at u;omega
      have next:=ih (B-t) (shortIter t x) (shortIter t y) (h+t)
        (fun j=>by simpa only [←(short_add ..).1] using sep (t+j))
        (after_budget cx t) (after_budget cy t) more
      have scale:h+t+1 ≤ 2*(h+1):=by dsimp [t];omega
      have z:=Nat.mul_le_mul_right (2^(d+1)) scale
      rw [pow_succ (2:ℕ) (d+1)]
      have tl:t ≤ B:=lb
      nlinarith only [next,z,Nat.sub_add_cancel tl]

/-- Uniform all-prefix price for any two honest integer shortcut
paths which never coincide. Equal bits consume one bit of the nonzero
input difference and a disagreement can at most double the elapsed budget. -/
theorem hamming_integer_price {B x y h:ℕ}(sep:∀t,shortIter t x≠shortIter t y)
    (cx:x+1 ≤ 2^h)(cy:y+1 ≤ 2^h):
    B+(h+1) ≤ (h+1)*2^(parityHamming B x y+1):=budget_by_d _ _ _ _ _ sep cx cy le_rfl

end CollatzLib.CycleShape
