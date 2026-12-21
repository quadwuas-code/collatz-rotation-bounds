import CollatzLib.HalfPartner
import CollatzLib.SixteenWordPrice
namespace CollatzLib.CycleShape.RankRate
open CollatzLib.CycleShape.RankCost
open Collatz
-- Reuse the elementary leading-match induction of HammingRuns.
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

noncomputable def alpha:ℝ:=Real.log 3/Real.log 2
noncomputable def bits (x:Nat):ℝ:=Real.log ((x:ℝ)+1)/Real.log 2
theorem alpha_laws:3/2<alpha ∧ alpha<2:=by
  have l2:=Real.log_pos (by norm_num:(1:ℝ)<2)
  have lo:=Real.log_lt_log (by positivity:0<(2:ℝ)^3) (by norm_num:(2:ℝ)^3<3^2)
  have hi:=Real.log_lt_log (by norm_num:(0:ℝ)<3) (by norm_num:(3:ℝ)<2^2)
  rw [Real.log_pow,Real.log_pow] at lo;rw [Real.log_pow] at hi;push_cast at lo hi
  exact ⟨(lt_div_iff₀ l2).mpr (by linarith),(div_lt_iff₀ l2).mpr (by linarith)⟩

private theorem bit_nonneg (x:Nat):0≤bits x:=
  div_nonneg (Real.log_nonneg (by have :=Nat.cast_nonneg (α:=ℝ) x;linarith)) (Real.log_nonneg (by norm_num))
private theorem bits_step (x:Nat):bits (shortStep x)≤bits x+(alpha-1):=by
  have one:2*(shortStep x+1)≤3*(x+1):=by by_cases ev:x%2=0 <;> simp [shortStep,ev] <;> omega
  have e:(2:ℝ)*((shortStep x:ℝ)+1)≤3*((x:ℝ)+1):=by exact_mod_cast one
  have q:=Real.log_le_log (by positivity) e
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity)] at q
  have l2:=Real.log_pos (by norm_num:(1:ℝ)<2)
  dsimp only [bits,alpha];apply (div_le_iff₀ l2).mpr
  rw [add_mul,sub_mul,div_mul_cancel₀ _ l2.ne',div_mul_cancel₀ _ l2.ne',one_mul];linarith only [q]

private theorem bits_iter (x t:Nat):bits (shortIter t x)≤bits x+(alpha-1)*t:=by
  induction t with
  | zero=>simp [shortIter]
  | succ t ih=>
    rw [(short_add t 1 x).1];change bits (shortStep (shortIter t x))≤_
    push_cast;linarith only [bits_step (shortIter t x),ih]

private theorem match_bits {x y L:Nat}{h:ℝ}(ne:x≠y)(cx:bits x≤h)(cy:bits y≤h)
    (same:windowWord L x=windowWord L y):(L:ℝ)<h:=by
  wlog xy:x≤y generalizing x y
  · exact this ne.symm cy cx same.symm (by omega)
  have dv:2^L∣y-x:=(Nat.modEq_iff_dvd' xy).mp ((windowWord_eq_iff ..).mp same)
  have top:2^L<y+1:=(Nat.le_of_dvd (by omega) dv).trans_lt (by omega)
  have z:=Real.log_lt_log (by positivity:0<(2:ℝ)^L) (by exact_mod_cast top:(2:ℝ)^L<(y:ℝ)+1)
  rw [Real.log_pow] at z
  exact ((lt_div_iff₀ (Real.log_pos (by norm_num:(1:ℝ)<2))).mpr z).trans_le cy

private theorem exact_cost (d:Nat):∀(B x y:Nat)(h:ℝ),(∀t,shortIter t x≠shortIter t y)→
    bits x≤h→bits y≤h→parityHamming B x y≤d→
    (alpha-1)*B+(h+1)≤alpha^(d+1)*(h+1):=by
  have a:=alpha_laws.1;have g:0<alpha-1:=by linarith
  have terminal (j B:Nat)(h:ℝ)(hp:0≤h)(small:(B:ℝ)≤h+1):
      (alpha-1)*B+(h+1)≤alpha^(j+1)*(h+1):=by
    have pw:1≤alpha^j:=one_le_pow₀ (by linarith) 
    have scale:=mul_le_mul_of_nonneg_left small g.le
    have z:=mul_le_mul_of_nonneg_right pw (show 0≤alpha*(h+1) by positivity)
    rw [pow_succ];nlinarith only [scale,z]
  induction d with
  | zero=>
    intro B x y h sep cx cy few
    obtain ⟨n,match_,more⟩:=lead_facts B x y
    have len:=match_bits (sep 0) cx cy match_
    by_cases same:leadingMatch B x y=B
    · rw [same] at len;apply terminal 0 B h ((bit_nonneg _).trans cx);linarith
    · have z:=more (by omega);omega
  | succ d ih=>
    intro B x y h sep cx cy few
    let L:=leadingMatch B x y
    obtain ⟨n,match_,more⟩:=lead_facts B x y
    have len:(L:ℝ)<h:=match_bits (sep 0) cx cy match_
    by_cases same:L=B
    · rw [same] at len;apply terminal _ B h ((bit_nonneg _).trans cx);linarith
    · have lb:L<B:=by change L≤B at n;omega
      let t:=L+1;let h':=h+(alpha-1)*t
      have tl:t≤B:=lb
      have tv:(t:ℝ)≤h+1:=by dsimp [t];push_cast;linarith
      have e:=more lb
      change parityHamming B x y=1+parityHamming (B-t) (shortIter t x) (shortIter t y) at e
      have next:=ih (B-t) (shortIter t x) (shortIter t y) h'
        (fun j=>by simpa only [←(short_add ..).1] using sep (t+j))
        ((bits_iter x t).trans (by dsimp [h'];linarith)) ((bits_iter y t).trans (by dsimp [h'];linarith)) (by omega)
      have scale:h'+1≤alpha*(h+1):=by
        have z:=mul_le_mul_of_nonneg_left tv g.le;dsimp [h'];nlinarith only [z]
      rw [Nat.cast_sub tl] at next;rw [pow_succ alpha (d+1)]
      have z:=mul_le_mul_of_nonneg_left scale (show 0≤alpha^(d+1) by positivity)
      dsimp only [h'] at next;nlinarith only [next,z]

/-- Exact leading exponential base log₂3 rather than a rational rounded
power. The inequality is valid for arbitrarily many mismatches. -/
theorem sharp_pair_price {b x y d:Nat}{h:ℝ}(sep:∀t,shortIter t x≠shortIter t y)
    (cx:bits x≤h)(cy:bits y≤h)(few:parityHamming b x y≤d):
    (alpha-1)*b+(h+1)≤alpha^(d+1)*(h+1):=exact_cost d b x y h sep cx cy few
end CollatzLib.CycleShape.RankRate
