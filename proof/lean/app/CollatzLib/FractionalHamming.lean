import CollatzLib.HammingCycle
namespace CollatzLib.CycleShape.RankCost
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

private theorem single_multiple (x:Nat):2*(shortStep x+1)≤3*(x+1):=by
  by_cases ev:x%2=0 <;> simp [shortStep,ev] <;> omega

private theorem growth {M Q x H:Nat}(ratio:3^M≤2^(M+Q))(size:(x+1)^M≤2^H)(t:Nat):
    (shortIter t x+1)^M≤2^(H+Q*t):=by
  induction t with
  | zero=>simpa [shortIter] using size
  | succ t ih=>
    let v:=shortIter t x
    have one:=Nat.pow_le_pow_left (single_multiple v) M
    rw [Nat.mul_pow,Nat.mul_pow] at one
    rw [pow_add] at ratio
    have cor: (shortStep v+1)^M≤2^Q*(v+1)^M:=by
      apply (Nat.mul_le_mul_left_iff (Nat.two_pow_pos M)).mp
      exact one.trans ((Nat.mul_le_mul_right _ ratio).trans_eq (Nat.mul_assoc ..))
    rw [(short_add t 1 x).1]
    change (shortStep v+1)^M≤_
    rw [Nat.mul_succ,←Nat.add_assoc,pow_add,Nat.mul_comm _ (2^Q)]
    exact cor.trans (Nat.mul_le_mul_left _ ih)

private theorem match_scaled {x y M H L:Nat}(mp:0< M)(ne:x≠y)
    (cx:(x+1)^M≤2^H)(cy:(y+1)^M≤2^H)(same:windowWord L x=windowWord L y):M*L<H:=by
  wlog xy:x≤y generalizing x y
  · exact this ne.symm cy cx same.symm (by omega)
  have dv:2^L∣y-x:=(Nat.modEq_iff_dvd' xy).mp ((windowWord_eq_iff ..).mp same)
  have sm:2^L<y+1:=(Nat.le_of_dvd (by omega) dv).trans_lt (by omega)
  have pw:((2:Nat)^L)^M<2^H:=(Nat.pow_lt_pow_left sm mp.ne').trans_le cy
  rw [←pow_mul,Nat.mul_comm L M] at pw
  exact (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp pw

private theorem fractional_cost (M Q:Nat)(mp:0< M)(ratio:3^M≤2^(M+Q))(d:Nat):
    ∀ B x y H, (∀k,shortIter k x≠shortIter k y)→(x+1)^M≤2^H→(y+1)^M≤2^H→
    parityHamming B x y≤d→
    M^(d+1)*(Q*B+(H+M-1))≤(M+Q)^(d+1)*(H+M-1):=by
  have mon (d:Nat):M^d≤(M+Q)^d:=Nat.pow_le_pow_left (by omega) _
  have terminal (d B H:Nat)(small:M*B<H):
      M^(d+1)*(Q*B+(H+M-1))≤(M+Q)^(d+1)*(H+M-1):=by
    let k:=H+M-1
    have base:M*B≤k:=by dsimp [k];omega
    have one:M*(Q*B+k)≤(M+Q)*k:=by nlinarith only [Nat.mul_le_mul_left Q base]
    rw [pow_succ,pow_succ];change M^d*M*(Q*B+k)≤(M+Q)^d*(M+Q)*k
    rw [Nat.mul_assoc,Nat.mul_assoc];exact Nat.mul_le_mul (mon d) one
  induction d with
  | zero=>
    intro B x y H sep cx cy dm
    obtain ⟨le,w,f⟩:=lead_facts B x y
    have small:=match_scaled mp (sep 0) cx cy w
    by_cases e:leadingMatch B x y=B
    · rw [e] at small;exact terminal 0 B H small
    · have z:=f (by omega);omega
  | succ d ih=>
    intro B x y H sep cx cy dm
    let L:=leadingMatch B x y
    obtain ⟨le,w,f⟩:=lead_facts B x y
    have small:M*L<H:=match_scaled mp (sep 0) cx cy w
    by_cases e:L=B
    · rw [e] at small;exact terminal _ B H small
    · have lb:L<B:=by change L≤B at le;omega
      let t:=L+1;let V:=H+M-1;let W:=H+Q*t+M-1
      have tl:t≤B:=lb
      have tm:M*t≤V:=by dsimp [t,V];rw [Nat.mul_succ];omega
      have ze:W=V+Q*t:=by dsimp [W,V];omega
      have scale:M*W≤(M+Q)*V:=by rw [ze];nlinarith only [Nat.mul_le_mul_left Q tm]
      have dm_:=f lb
      change parityHamming B x y=1+parityHamming (B-t) (shortIter t x) (shortIter t y) at dm_
      have sub:=ih (B-t) (shortIter t x) (shortIter t y) (H+Q*t)
        (fun s=>by simpa only [←(short_add ..).1] using sep (t+s))
        (growth ratio cx t) (growth ratio cy t) (by omega)
      have arg:Q*(B-t)+W=Q*B+V:=by rw [ze];nlinarith only [congrArg (Q*·) (Nat.sub_add_cancel tl)]
      change M^(d+1)*(Q*(B-t)+W)≤(M+Q)^(d+1)*W at sub
      rw [arg] at sub
      change M^(d+1+1)*(Q*B+V)≤(M+Q)^(d+1+1)*V
      rw [pow_succ M (d+1),pow_succ (M+Q) (d+1)]
      nlinarith only [Nat.mul_le_mul_left M sub,Nat.mul_le_mul_left ((M+Q)^(d+1)) scale]

/-- If the parity words of two distinct synchronous paths differ only d
times, the length price grows like (1+Q/M)^d, not 2^d, whenever
3^M ≤ 2^(M+Q). H is a fractional-bit budget, so there is no rounding
cost each time a mismatch occurs. -/
theorem fractional_hamming_price {M Q B x y H d:Nat}(mp:0< M)(ratio:3^M≤2^(M+Q))
    (sep:∀k,shortIter k x≠shortIter k y)(cx:(x+1)^M≤2^H)(cy:(y+1)^M≤2^H)
    (few:parityHamming B x y≤d):
    M^(d+1)*(Q*B+(H+M-1))≤(M+Q)^(d+1)*(H+M-1):=
  fractional_cost M Q mp ratio d B x y H sep cx cy few
end CollatzLib.CycleShape.RankCost
