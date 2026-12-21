import CollatzLib.OddMismatchMass
namespace CollatzLib.CycleShape.ValuationDistance
open Collatz TurnSpread RankRate
noncomputable def leadOdd:Nat→Nat→Nat→Nat
  | 0, _, _ => 0
  | n+1, x, y => if hopExp x=hopExp y then leadOdd n (hop x) (hop y)+1 else 0
theorem odd_lead_facts (B x y:ℕ):
    let L:=leadOdd B x y
    L ≤ B ∧ oddWord L x=oddWord L y ∧
      (L< B → oddHamming B x y=1+oddHamming (B-(L+1)) (hopIter (L+1) x) (hopIter (L+1) y)):=by
  induction B generalizing x y with
  | zero=>simp [leadOdd,oddWord]
  | succ b ih=>
    by_cases eq:hopExp x=hopExp y
    · obtain ⟨sm,w,f⟩:=ih (hop x) (hop y)
      let l:=leadOdd b (hop x) (hop y)
      change l ≤ b at sm
      simp only [leadOdd,if_pos eq]
      refine ⟨by omega,?_,?_⟩
      · simp only [oddWord,eq,w]
      · intro small
        have z:=f (by omega)
        change oddHamming (b+1) x y=1+oddHamming (b+1-(l+1+1)) (hopIter (l+1+1) x) (hopIter (l+1+1) y)
        rw [oddHamming,if_pos eq,Nat.zero_add,show b+1-(l+1+1)=b-(l+1) by omega]
        exact z
    · simp only [leadOdd,if_neg eq,oddWord,zero_le,zero_add,Nat.zero_lt_succ,true_implies,true_and]
      simp [oddHamming,eq,hopIter]

private theorem bit_nonneg (x:Nat):0≤bits x:=
  div_nonneg (Real.log_nonneg (by have :=Nat.cast_nonneg (α:=ℝ) x;linarith)) (Real.log_nonneg (by norm_num))
private theorem bits_step (x:Nat)(ox:x%2=1):bits (hop x)≤bits x+(alpha-1):=by
  have ep:=hopExp_pos ox
  have pow:(2:Nat)≤2^hopExp x:=Nat.pow_le_pow_right (by decide:0<2) ep
  have eq:=(hop_factor x).1
  have v:=Nat.mul_le_mul_right (hop x) pow
  have one:2*(hop x+1)≤3*(x+1):=by omega
  have e:(2:ℝ)*((hop x:ℝ)+1)≤3*((x:ℝ)+1):=by exact_mod_cast one
  have q:=Real.log_le_log (by positivity) e
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) (by positivity)] at q
  have l2:=Real.log_pos (by norm_num:(1:ℝ)<2)
  dsimp only [bits,alpha];apply (div_le_iff₀ l2).mpr
  rw [add_mul,sub_mul,div_mul_cancel₀ _ l2.ne',div_mul_cancel₀ _ l2.ne',one_mul];linarith only [q]

theorem odd_bits_iter (x t:Nat)(ox:x%2=1):bits (hopIter t x)≤bits x+(alpha-1)*t:=by
  induction t with
  | zero=>simp [hopIter]
  | succ t ih=>
    rw [(hop_chain t 1 x).1];change bits (hop (hopIter t x))≤_
    push_cast;linarith only [bits_step (hopIter t x) ((hop_bridge t x ox).2.2.1),ih]

theorem odd_match_bits {x y L:Nat}{h:ℝ}(ox:x%2=1)(oy:y%2=1)(ne:x≠y)(cx:bits x≤h)(cy:bits y≤h)
    (same:oddWord L x=oddWord L y):(L:ℝ)<h:=by
  wlog xy:x≤y generalizing x y
  · exact this oy ox ne.symm cy cx same.symm (by omega)
  let w:=oddWord L x
  have cx':=word_affine (oddWord_follows L x ox)
  have cy':=word_affine (oddWord_follows L y oy)
  rw [←same] at cy'
  let Q:=2^clock w;let P:=3^w.length
  change Q*hopIter L x=P*x+TurnSpread.offset w at cx'
  change Q*hopIter L y=P*y+TurnSpread.offset w at cy'
  have eq:Q*(hopIter L y-hopIter L x)=P*(y-x):=by rw [Nat.mul_sub,Nat.mul_sub];omega
  have cop:Q.Coprime P:=((by decide:Nat.Coprime 2 3).pow_left _).pow_right _
  have d:Q ∣ y-x:=cop.dvd_of_dvd_mul_left ⟨_,eq.symm⟩
  have v:=Nat.le_of_dvd (by omega:0< y-x) d
  have clk:L≤clock w:=by rw [←oddWord_length L x];exact clock_length w
  have top:2^L<y+1:=(Nat.pow_le_pow_right (by decide:0<2) clk).trans_lt (by omega)
  have z:=Real.log_lt_log (by positivity:0<(2:ℝ)^L) (by exact_mod_cast top:(2:ℝ)^L<(y:ℝ)+1)
  rw [Real.log_pow] at z
  exact ((lt_div_iff₀ (Real.log_pos (by norm_num:(1:ℝ)<2))).mpr z).trans_le cy

private theorem exact_cost (d:Nat):∀(B x y:Nat)(h:ℝ),x%2=1→y%2=1→(∀t,hopIter t x≠hopIter t y)→
    bits x≤h→bits y≤h→ oddHamming B x y≤d→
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
    intro B x y h ox oy sep cx cy few
    obtain ⟨n,match_,more⟩:=odd_lead_facts B x y
    have len:=odd_match_bits ox oy (sep 0) cx cy match_
    by_cases same:leadOdd B x y=B
    · rw [same] at len;apply terminal 0 B h ((bit_nonneg _).trans cx);linarith
    · have z:=more (by omega);omega
  | succ d ih=>
    intro B x y h ox oy sep cx cy few
    let L:=leadOdd B x y
    obtain ⟨n,match_,more⟩:=odd_lead_facts B x y
    have len:(L:ℝ)<h:=odd_match_bits ox oy (sep 0) cx cy match_
    by_cases same:L=B
    · rw [same] at len;apply terminal _ B h ((bit_nonneg _).trans cx);linarith
    · have lb:L<B:=by change L≤B at n;omega
      let t:=L+1;let h':=h+(alpha-1)*t
      have tl:t≤B:=lb
      have tv:(t:ℝ)≤h+1:=by dsimp [t];push_cast;linarith
      have e:=more lb
      change oddHamming B x y=1+oddHamming (B-t) (hopIter t x) (hopIter t y) at e
      have next:=ih (B-t) (hopIter t x) (hopIter t y) h' ((hop_bridge t x ox).2.2.1) ((hop_bridge t y oy).2.2.1)
        (fun j=>by simpa only [←(hop_chain ..).1] using sep (t+j))
        ((odd_bits_iter x t ox).trans (by dsimp [h'];linarith)) ((odd_bits_iter y t oy).trans (by dsimp [h'];linarith)) (by omega)
      have scale:h'+1≤alpha*(h+1):=by
        have z:=mul_le_mul_of_nonneg_left tv g.le;dsimp [h'];nlinarith only [z]
      rw [Nat.cast_sub tl] at next;rw [pow_succ alpha (d+1)]
      have z:=mul_le_mul_of_nonneg_left scale (show 0≤alpha^(d+1) by positivity)
      dsimp only [h'] at next;nlinarith only [next,z]

theorem odd_pair_price {a x y s:Nat}{h:ℝ}(ox:x%2=1)(oy:y%2=1)(sep:∀t,hopIter t x≠hopIter t y)
    (cx:bits x≤h)(cy:bits y≤h)(few : oddHamming a x y ≤ s):
    (alpha-1)*a+(h+1)≤alpha^(s+1)*(h+1):=exact_cost s a x y h ox oy sep cx cy few
end CollatzLib.CycleShape.ValuationDistance
