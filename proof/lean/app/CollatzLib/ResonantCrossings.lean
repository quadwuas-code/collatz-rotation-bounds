import CollatzLib.MantissaCrossings
namespace CollatzLib.CycleShape
open Collatz

private theorem cell_le_zero {x y:ℕ} (xp:0<x) (yp:0<y):
    dyadicCell x y≤0 ↔ x≤y:=by simpa using cell_le_neg_iff xp yp 0

/-- A strict reversal of any two lifts implies the corresponding counted
crossing between the original sources, independent of lift scale. -/
theorem lift_reversal_cross {x y p q:ℕ} (xp:0<x) (yp:0<y)
    (before:2^p*x<2^q*y) (after:2^q*(3*y+1)<2^p*(3*x+1)):
    hasDyadicCross x y:=by
  have a:dyadicCell (2^p*x) (2^q*y)≤0:=(cell_le_zero (by positivity) (by positivity)).mpr before.le
  have b:0<dyadicCell (2^p*(3*x+1)) (2^q*(3*y+1)):=by
    by_contra! bad;exact (not_le_of_gt after) ((cell_le_zero (by positivity) (by positivity)).mp bad)
  rw [dyadicCell_factor xp yp rfl rfl] at a
  rw [dyadicCell_factor (x:=2^p*(3*x+1)) (y:=2^q*(3*y+1)) (e:=p) (f:=q) (by positivity) (by positivity) rfl rfl] at b
  unfold hasDyadicCross;omega

private theorem lift_next (i n:ℕ):liftAt (i+1) n=2^hopTime i n*(3*hopIter i n+1):=by
  rw [lift_chain];congr 1
  change 2^(hopExp (hopIter i n)+0)*hop (hopIter i n)=3*hopIter i n+1
  simpa using (hop_factor (hopIter i n)).1.symm

private theorem lift_period (a n:ℕ) (back:hopIter a n=n) (i:ℕ):
    liftAt (i+a) n=2^hopTime a n*liftAt i n:=by rw [Nat.add_comm,lift_chain,back]

private theorem different_lag_lifts {a s t n:ℕ} (ap:0<a) (sp:0<s) (sa:s<a)
    (odd:n%2=1) (back:hopIter a n=n)
    (first:∀u,0<u → u<a → hopIter u n≠n) (i:ℕ):
    liftAt (i+s) n≠2^t*liftAt i n:=by
  intro eq
  change 2^hopTime (i+s) n*hopIter (i+s) n=2^t*(2^hopTime i n*hopIter i n) at eq
  rw [←Nat.mul_assoc,←pow_add] at eq
  have same:=odd_lift_exp (hop_bridge _ n odd).2.2.1 (hop_bridge _ n odd).2.2.1 eq
  rw [same] at eq
  have hit:=Nat.mul_left_cancel (Nat.two_pow_pos _) eq
  have per:ShortPeriodic n:=by
    refine ⟨hopTime a n,?_,?_⟩
    · have m:=(hop_bridge a n odd).2.2.2;omega
    · exact (hop_bridge a n odd).1.trans back
  rw [Nat.add_comm i s,(hop_chain s i n).1] at hit
  have perS:ShortPeriodic (hopIter s n):=by
    have e:=(hop_bridge s n odd).1
    rw [←e]
    obtain ⟨k,kp,ret⟩:=per
    refine ⟨k,kp,?_⟩
    rw [←(short_add _ _ _).1,Nat.add_comm,(short_add _ _ _).1,ret]
  exact first s sp sa (hop_inj_periodic perS per (hop_bridge s n odd).2.2.1 odd hit)

/-- A given integer lift slope a*t=b*s cannot be everywhere strictly
above or below a first-return cycle of that mean. Both signs occur even
on the s-step arithmetic progression through any origin. -/
private theorem resonance_signs {a b s t n:ℕ} (ap:0<a) (sp:0<s) (sa:s<a)
    (odd:n%2=1) (back:hopIter a n=n) (endTime:hopTime a n=b)
    (first:∀u,0<u → u<a → hopIter u n≠n) (res:a*t=b*s) :
    (∃i:ℕ,liftAt (i+s) n<2^t*liftAt i n) ∧
    (∃i:ℕ,2^t*liftAt i n<liftAt (i+s) n):=by
  have neq:=different_lag_lifts (t:=t) ap sp sa odd back first
  have close:liftAt (a*s) n=2^(a*t)*n:=by
    unfold liftAt;rw [Nat.mul_comm a s,(hop_mult_counts back s).1,(hop_mult_counts back s).2,endTime,res,Nat.mul_comm b s]
  have zero:liftAt 0 n=n:=by simp [liftAt,hopTime,hopIter]
  constructor
  · by_contra! no
    have hi(i:ℕ):2^t*liftAt i n<liftAt (i+s) n:=lt_of_le_of_ne (no i) (neq i).symm
    have large(j:ℕ):0<j → 2^(j*t)*n<liftAt (j*s) n:=by
      cases j with
      | zero=>omega
      | succ j=>
        induction j with
        | zero=>intro _;simpa [zero] using hi 0
        | succ j ih=>
          intro _
          have z:=hi ((j+1)*s)
          have p:=Nat.mul_lt_mul_of_pos_left (ih (by omega)) (Nat.two_pow_pos t)
          rw [Nat.succ_mul (j+1) t,Nat.succ_mul (j+1) s,pow_add]
          nlinarith only [p,z]
    exact (ne_of_lt (large a ap)) close.symm
  · by_contra! no
    have hi(i:ℕ):liftAt (i+s) n<2^t*liftAt i n:=lt_of_le_of_ne (no i) (neq i)
    have small(j:ℕ):0<j → liftAt (j*s) n<2^(j*t)*n:=by
      cases j with
      | zero=>omega
      | succ j=>
        induction j with
        | zero=>intro _;simpa [zero] using hi 0
        | succ j ih=>
          intro _
          have z:=hi ((j+1)*s)
          have p:=Nat.mul_lt_mul_of_pos_left (ih (by omega)) (Nat.two_pow_pos t)
          rw [Nat.succ_mul (j+1) t,Nat.succ_mul (j+1) s,pow_add]
          nlinarith only [p,z]
    exact (ne_of_lt (small a ap)) close

end CollatzLib.CycleShape

namespace CollatzLib.CycleShape
open Collatz

private theorem periodic_pred_mod {P:ℕ → Prop} {a:ℕ} (ap:0<a)
    (period:∀i,P (i+a) ↔ P i) (i:ℕ) : P (i%a) ↔ P i:=by
  have jump(k p:ℕ):P (p+k*a)↔P p:=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [Nat.succ_mul,←Nat.add_assoc,period,ih]
  have e:i%a+(i/a)*a=i:=by rw [Nat.mul_comm, Nat.mod_add_div]
  have v:=jump (i/a) (i%a);rw [e] at v;exact v.symm

/-- Every exactly resonant separation along a primitive integer cycle
has its OWN ordered crossing. The endpoints are not arbitrary members:
they are precisely s odd steps apart. -/
private theorem resonant_lag_sandwich {a b s t n:ℕ} (ap:0<a) (sp:0<s) (sa:s<a)
    (odd:n%2=1) (back:hopIter a n=n) (endTime:hopTime a n=b)
    (first:∀u,0<u → u<a → hopIter u n≠n) (res:a*t=b*s):
    ∃i<a,2^(t+hopTime i n)*hopIter i n<2^hopTime (i+s) n*hopIter (i+s) n ∧
      2^hopTime (i+s) n*(3*hopIter (i+s) n+1)<2^(t+hopTime i n)*(3*hopIter i n+1):=by
  let P(i:ℕ):Prop:=2^t*liftAt i n<liftAt (i+s) n
  have per(i:ℕ):P (i+a)↔P i:=by
    unfold P;rw [show i+a+s=(i+s)+a by omega,lift_period a n back (i+s),lift_period a n back i]
    rw [Nat.mul_left_comm (2^t),Nat.mul_lt_mul_left (Nat.two_pow_pos _)]
  obtain ⟨⟨v,neg⟩,⟨u,pos⟩⟩:=resonance_signs ap sp sa odd back endTime first res
  have pu:P u:=pos
  have nv:¬P v:=not_lt_of_gt neg
  have flip:∃i<a,P i ∧ ¬P (i+1):=by
    by_contra! bad
    have advances(i:ℕ)(hit:P i):P (i+1):=by
      have m:P (i%a):=(periodic_pred_mod ap per i).mpr hit
      have r:P (i%a+1):=bad _ (Nat.mod_lt _ ap) m
      have tr (j:ℕ):P ((j%a+1)%a) ↔ P (j+1):=by
        rw [Nat.mod_add_mod,periodic_pred_mod ap per]
      exact (tr i).mp ((periodic_pred_mod ap per _).mpr r)
    have future(j:ℕ):P (u+j):=by
      induction j with
      | zero=>simpa using pu
      | succ j ih=>exact advances _ ih
    have un:u≤u*a:=Nat.le_mul_of_pos_right u ap
    have q:u+(u*a-u+v)=v+u*a:=by omega
    have f:=future (u*a-u+v);rw [q] at f
    have raw:(v+u*a)%a=v%a:=by simp
    have fm: P ((v+u*a)%a):=(periodic_pred_mod ap per _).mpr f
    rw [raw] at fm;exact nv ((periodic_pred_mod ap per v).mp fm)
  obtain ⟨i,ia,lower,np⟩:=flip
  have upper:liftAt ((i+1)+s) n<2^t*liftAt (i+1) n:=by
    apply lt_of_le_of_ne (le_of_not_gt np) (different_lag_lifts ap sp sa odd back first (i+1))
  change 2^t*(2^hopTime i n*hopIter i n)<2^hopTime (i+s) n*hopIter (i+s) n at lower
  rw [←Nat.mul_assoc,←pow_add] at lower
  rw [show i+1+s=(i+s)+1 by omega,lift_next,lift_next,←Nat.mul_assoc,←pow_add] at upper
  exact ⟨i,ia,lower,upper⟩

/-- Every exactly resonant separation along a primitive integer cycle
has its OWN ordered crossing. The endpoints are not arbitrary members:
they are precisely s odd steps apart. -/
theorem resonant_lag_cross {a b s t n:ℕ} (ap:0<a) (sp:0<s) (sa:s<a)
    (odd:n%2=1) (back:hopIter a n=n) (endTime:hopTime a n=b)
    (first:∀u,0<u → u<a → hopIter u n≠n) (res:a*t=b*s):
    ∃i<a, hasDyadicCross (hopIter i n) (hopIter (i+s) n):=by
  obtain ⟨i,ia,lower,upper⟩:=resonant_lag_sandwich ap sp sa odd back endTime first res
  have ho (j:ℕ):0<hopIter j n:=by have z:=(hop_bridge j n odd).2.2.1;omega
  exact ⟨i,ia,lift_reversal_cross (ho i) (ho (i+s)) lower upper⟩

end CollatzLib.CycleShape

namespace CollatzLib.CycleShape
open Collatz

/-- The crossing exponent is determined rather than chosen: the very
same block has t-d halvings and ends at the smaller value's binary
extension by d bits. In particular d≥3, independent of orbit scale. -/
theorem resonant_window_deficit {a b s t n:ℕ} (ap:0<a) (sp:0<s) (sa:s<a)
    (odd:n%2=1) (back:hopIter a n=n) (endTime:hopTime a n=b)
    (first:∀u,0<u → u<a → hopIter u n≠n) (res:a*t=b*s):
    ∃i<a,∃d c:ℕ,3≤d ∧ hopTime s (hopIter i n)+d=t ∧ 0<c ∧
      hopIter (i+s) n=2^d*hopIter i n+c ∧ 3*c+1<2^d:=by
  obtain ⟨i,ia,low,high⟩:=resonant_lag_sandwich ap sp sa odd back endTime first res
  let x:=hopIter i n;let y:=hopIter (i+s) n
  let h:=hopTime s x
  have he:hopTime (i+s) n=hopTime i n+h:=(hop_chain i s n).2
  rw [he,Nat.add_comm t,pow_add,pow_add,Nat.mul_assoc,Nat.mul_assoc,
    Nat.mul_lt_mul_left (Nat.two_pow_pos _)] at low
  rw [he,Nat.add_comm t,pow_add,pow_add,Nat.mul_assoc,Nat.mul_assoc,
    Nat.mul_lt_mul_left (Nat.two_pow_pos _)] at high
  change 2^t*x<2^h*y at low
  change 2^h*(3*y+1)<2^t*(3*x+1) at high
  have ht:h<t:=by
    by_contra! nt
    have pow:=Nat.pow_le_pow_right (by decide : 0<2) nt
    nlinarith only [pow,low,high]
  let d:=t-h
  have ht':t=h+d:=by dsimp [d];omega
  rw [ht',pow_add,Nat.mul_assoc,Nat.mul_lt_mul_left (Nat.two_pow_pos _)] at low high
  let c:=y-2^d*x
  have cp:0<c:=by dsimp [c];omega
  have eq:y=2^d*x+c:=by dsimp [c];omega
  have bound:3*c+1<2^d:=by rw [eq] at high;nlinarith only [high]
  have big:3≤d:=by
    by_contra! bad;have pow:=Nat.pow_le_pow_right (by decide : 0<2) (show d≤2 by omega)
    change 2^d≤4 at pow;omega
  exact ⟨i,ia,d,c,big,ht'.symm,cp,eq,bound⟩

end CollatzLib.CycleShape
