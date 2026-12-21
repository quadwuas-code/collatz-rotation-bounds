import CollatzLib.TwoSidedOddHeight
namespace CollatzLib.CycleShape.ValuationDistance
open Collatz RankRate TurnSpread CollatzLib.BasinWordBarrier

theorem word_divisors {w:List Nat}{x y X Y:Nat}(fx:Follows w x X)(fy:Follows w y Y):
    2^clock w ∣ y-x ∧ 3^w.length ∣ Y-X:=by
  have ax:=word_affine fx;have ay:=word_affine fy
  have eq:2^clock w*(Y-X)=3^w.length*(y-x):=by rw [Nat.mul_sub,Nat.mul_sub];omega
  have cp:Nat.Coprime (2^clock w) (3^w.length):=((by decide:Nat.Coprime 2 3).pow_left _).pow_right _
  exact ⟨cp.dvd_of_dvd_mul_left ⟨_,eq.symm⟩,cp.symm.dvd_of_dvd_mul_left ⟨_,eq⟩⟩

private theorem seam_bits_order {x y u v L T:Nat}{h:ℝ}(lt:x<y)(cy:bits y≤h)
    (ox:x%2=1)(oy:y%2=1)(ou:u%2=1)(ov:v%2=1)
    (rx:hopIter T u=x)(ry:hopIter T v=y)(pre:oddWord L x=oddWord L y)(post:oddWord T u=oddWord T v):
    ((L+T:Nat):ℝ)<h:=by
  have py:=oddWord_follows L y oy;rw [←pre] at py
  have vy:=oddWord_follows T v ov;rw [←post,ry] at vy
  have ux:=oddWord_follows T u ou;rw [rx] at ux
  have pp:=(word_divisors (oddWord_follows L x ox) py).1
  have qq:=(word_divisors ux vy).2;rw [oddWord_length] at qq
  have cp:Nat.Coprime (2^clock (oddWord L x)) (3^T):=((by decide:Nat.Coprime 2 3).pow_left _).pow_right _
  have full:=Nat.le_of_dvd (by omega:0<y-x) (cp.mul_dvd_of_dvd_of_dvd pp qq)
  have leng:=clock_length (oddWord L x);rw [oddWord_length] at leng
  have small:2^(L+T)≤y-x:=by
    rw [Nat.pow_add]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) leng) (Nat.pow_le_pow_left (by decide) _)).trans full
  have z:=Real.log_lt_log (by positivity:0<(2:ℝ)^(L+T)) (by exact_mod_cast small.trans_lt (by omega:y-x<y+1):(2:ℝ)^(L+T)<(y:ℝ)+1)
  rw [Real.log_pow] at z
  exact ((lt_div_iff₀ (Real.log_pos (by norm_num:(1:ℝ)<2))).mpr z).trans_le cy

theorem seam_bits {x y u v L T:Nat}{h:ℝ}(ne:x≠y)(cx:bits x≤h)(cy:bits y≤h)
    (ox:x%2=1)(oy:y%2=1)(ou:u%2=1)(ov:v%2=1)
    (rx:hopIter T u=x)(ry:hopIter T v=y)(pre:oddWord L x=oddWord L y)(post:oddWord T u=oddWord T v):
    ((L+T:Nat):ℝ)<h:=by
  rcases lt_or_gt_of_ne ne with p|p
  · exact seam_bits_order p cy ox oy ou ov rx ry pre post
  · exact seam_bits_order p cx oy ox ov ou ry rx pre.symm post.symm

theorem word_agrees {n x y:Nat}(all_:∀j,j<n→hopExp (hopIter j x)=hopExp (hopIter j y)):
    oddWord n x=oddWord n y:=by
  induction n generalizing x y with
  | zero=>rfl
  | succ n ih=>
    have h:=all_ 0 (by omega);change hopExp x=hopExp y at h
    simp only [oddWord,h,ih (fun j (jl:j<n)=>all_ (j+1) (by omega))]

theorem lead_agrees {n x y j:Nat}(small:j<leadOdd n x y):hopExp (hopIter j x)=hopExp (hopIter j y):=by
  induction n generalizing j x y with
  | zero=>simp [leadOdd] at small
  | succ n ih=>
    by_cases eq:hopExp x=hopExp y
    · rw [leadOdd,if_pos eq] at small
      cases j with | zero=>exact eq | succ j=>exact ih (x:=hop x) (y:=hop y) (j:=j) (by omega)
    · simp [leadOdd,eq] at small

def EndsMismatch (n x y:Nat):Prop:=∀j,n=j+1→hopExp (hopIter j x)≠hopExp (hopIter j y)

theorem zero_of_full {n x y:Nat}(end_:EndsMismatch n x y)(full:leadOdd n x y=n):n=0:=by
  by_contra! pos
  have last:=end_ (n-1) (by omega)
  exact last (lead_agrees (by rw [full];omega))

/-- Charging only through a final mismatch, not another complete match panel. -/
theorem through_price (d:Nat):∀(n x y:Nat)(h:ℝ),x%2=1→y%2=1→(∀j,hopIter j x≠hopIter j y)→
    bits x≤h→bits y≤h→ oddHamming n x y≤d→EndsMismatch n x y→
    (alpha-1)*n+(h+1)≤alpha^d*(h+1):=by
  have al:=alpha_laws.1;have g:0<alpha-1:=by linarith
  have base (j:Nat)(x:Nat)(h:ℝ)(cx:bits x≤h):h+1≤alpha^j*(h+1):=by
    have bx:0≤bits x:=div_nonneg (Real.log_nonneg (by have :=Nat.cast_nonneg (α:=ℝ) x;linarith)) (Real.log_nonneg (by norm_num))
    have u:=mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith:1≤alpha) (n:=j)) (show 0≤h+1 by linarith);simpa only [one_mul] using u
  induction d with
  | zero=>
    intro n x y h ox oy se cx cy few end_
    obtain ⟨p,_,nxt⟩:=odd_lead_facts n x y
    have eq:leadOdd n x y=n:=by by_contra! bad;have e:=nxt (by omega);omega
    have z:=zero_of_full end_ eq;rw [z];norm_num
  | succ d ih=>
    intro n x y h ox oy se cx cy few end_
    let L:=leadOdd n x y
    obtain ⟨p,w,nxt⟩:=odd_lead_facts n x y
    change L≤n at p
    by_cases eq:L=n
    · have z:=zero_of_full end_ eq;rw [z];simp only [Nat.cast_zero,mul_zero,zero_add];exact base _ _ h cx
    · have lt:L<n:=by omega
      let t:=L+1;let H:=h+(alpha-1)*t
      have tl:t≤n:=lt
      have lb:(L:ℝ)<h:=odd_match_bits ox oy (se 0) cx cy w
      have q:=nxt lt
      change oddHamming n x y=1+oddHamming (n-t) (hopIter t x) (hopIter t y) at q
      have en:EndsMismatch (n-t) (hopIter t x) (hopIter t y):=by
        intro j je;rw [←(hop_chain ..).1,←(hop_chain ..).1];exact end_ (t+j) (by omega)
      have next:=ih (n-t) (hopIter t x) (hopIter t y) H (hop_bridge t x ox).2.2.1 (hop_bridge t y oy).2.2.1
        (fun j=>by simpa only [←(hop_chain ..).1] using se (t+j))
        ((odd_bits_iter x t ox).trans (by dsimp [H];linarith)) ((odd_bits_iter y t oy).trans (by dsimp [H];linarith)) (by omega) en
      have ts:(t:ℝ)≤h+1:=by dsimp [t];push_cast;linarith
      have sc:H+1≤alpha*(h+1):=by have i:=mul_le_mul_of_nonneg_left ts g.le;dsimp [H];nlinarith only [i]
      have mult:=mul_le_mul_of_nonneg_left sc (show 0≤alpha^d by positivity)
      rw [Nat.cast_sub tl] at next;rw [pow_succ];dsimp only [H] at next;nlinarith only [next,mult]
end CollatzLib.CycleShape.ValuationDistance
