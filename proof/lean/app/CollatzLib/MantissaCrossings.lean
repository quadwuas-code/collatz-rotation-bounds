import CollatzLib.CrossingBudget
import Mathlib
namespace CollatzLib.CycleShape

def oddMantissa (x:ℕ):ℚ := (x:ℚ)/2^x.log2

theorem oddMantissa_range {x:ℕ} (xp:0<x):1≤oddMantissa x ∧ oddMantissa x<2 := by
  have p:0<(2:ℚ)^x.log2:=by positivity
  constructor
  · apply (le_div_iff₀ p).mpr;rw [one_mul]
    exact_mod_cast Nat.log2_self_le xp.ne'
  · apply (div_lt_iff₀ p).mpr
    have e:=Nat.lt_log2_self (n:=x)
    rw [pow_succ,Nat.mul_comm _ 2] at e
    exact_mod_cast e

theorem oddMantissa_inj {x y:ℕ} (ox:x%2=1) (oy:y%2=1)
    (eq:oddMantissa x=oddMantissa y):x=y:=by
  unfold oddMantissa at eq
  have e: (x:ℚ)*2^y.log2=(y:ℚ)*2^x.log2:=(div_eq_div_iff (by positivity) (by positivity)).mp eq
  have n:2^y.log2*x=2^x.log2*y:=by
    rw [mul_comm _ x,mul_comm _ y];exact_mod_cast e
  have t:=odd_lift_exp ox oy n
  rw [t] at n
  exact Nat.mul_left_cancel (Nat.two_pow_pos _) n

private theorem ceil_unique {z:ℚ} (pos:0<z) (k:ℤ)
    (lo:(2:ℚ)^(k-1)<z) (hi:z≤(2:ℚ)^k):Int.clog 2 z=k:=by
  have upper:= (Int.le_zpow_iff_clog_le (b:=2) (by decide) pos).mp hi
  by_contra! n
  have lower:Int.clog 2 z≤k-1:=by omega
  exact (not_le_of_gt lo) ((Int.le_zpow_iff_clog_le (b:=2) (by decide) pos).mpr lower)

theorem ceil_scale {z:ℚ} (pos:0<z) (k:ℤ):
    Int.clog 2 ((2:ℚ)^k*z)=k+Int.clog 2 z:=by
  apply ceil_unique (by positivity)
  · rw [show k+Int.clog 2 z-1=k+(Int.clog 2 z-1) by ring,zpow_add₀ (by norm_num : (2:ℚ)≠0)]
    exact mul_lt_mul_of_pos_left (Int.zpow_pred_clog_lt_self (b:=2) (by decide) pos) (by positivity)
  · rw [zpow_add₀ (by norm_num : (2:ℚ)≠0)]
    exact mul_le_mul_of_nonneg_left (Int.self_le_zpow_clog (b:=2) (by decide) z) (by positivity)

/-- Exact ceiling base-two log of the ratio, computed over rationals. -/
def dyadicCell (x y:ℕ):ℤ:=Int.clog 2 ((x:ℚ)/y)

theorem dyadicCell_mantissa {x y:ℕ} (xp:0<x) (yp:0<y):
    dyadicCell x y=(x.log2:ℤ)-y.log2+(if oddMantissa y<oddMantissa x then 1 else 0):=by
  obtain ⟨xl,xu⟩:=oddMantissa_range xp
  obtain ⟨yl,yu⟩:=oddMantissa_range yp
  have yq:0<oddMantissa y:=by linarith
  have rp:0<oddMantissa x/oddMantissa y:=div_pos (by linarith) yq
  have step:(x:ℚ)/y=(2:ℚ)^((x.log2:ℤ)-y.log2)*(oddMantissa x/oddMantissa y):=by
    rw [zpow_sub₀ (by norm_num : (2:ℚ)≠0)];simp only [zpow_natCast,oddMantissa]
    field_simp
  rw [dyadicCell,step,ceil_scale rp]
  by_cases lt:oddMantissa y<oddMantissa x
  · rw [if_pos lt,ceil_unique rp 1]
    · norm_num;exact (lt_div_iff₀ yq).mpr (by linarith)
    · norm_num;exact (div_le_iff₀ yq).mpr (by linarith)
  · rw [if_neg lt,ceil_unique rp 0]
    · norm_num;apply (lt_div_iff₀ yq).mpr;linarith
    · norm_num;exact (div_le_iff₀ yq).mpr (by linarith)

theorem dyadicCell_factor {x y z w e f:ℕ} (zp:0<z) (wp:0<w)
    (hx:x=2^e*z) (hy:y=2^f*w):
    dyadicCell x y=(e:ℤ)-f+dyadicCell z w:=by
  have rat:(x:ℚ)/y=(2:ℚ)^((e:ℤ)-f)*((z:ℚ)/w):=by
    rw [hx,hy,zpow_sub₀ (by norm_num :(2:ℚ)≠0)]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, zpow_natCast];field_simp
  rw [dyadicCell,rat,ceil_scale (by positivity)];rfl

/-- There is at most one upward crossing for a given ordered pair. -/
theorem dyadicCell_rise_le_one {x y:ℕ} (xp:0<x) (yp:0<y):
    dyadicCell (3*x+1) (3*y+1)-dyadicCell x y≤1:=by
  have ratio:((3*x+1:ℕ):ℚ)/(3*y+1:ℕ) ≤ (2:ℚ)*((x:ℚ)/y):=by
    push_cast
    have px:(1:ℚ)≤x:=by exact_mod_cast xp
    have py:0<(y:ℚ):=by exact_mod_cast yp
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr px) py.le,px,py]
  have rp:0<(x:ℚ)/y:=by positivity
  have m:=Int.clog_mono_right (b:=2) (by positivity) ratio
  rw [←zpow_one (2:ℚ),ceil_scale rp] at m
  unfold dyadicCell
  omega

end CollatzLib.CycleShape

namespace CollatzLib.CycleShape

/-- A separation crosses an integer ceiling-log octave. At most one octave
can be crossed; the upward orientation will be the smaller odd member. -/
def hasDyadicCross (x y:ℕ):Prop:=dyadicCell x y<dyadicCell (3*x+1) (3*y+1)
instance (x y:ℕ):Decidable (hasDyadicCross x y):=inferInstanceAs (Decidable (_<_))

theorem cross_source_lt {x y:ℕ} (xp:0<x) (yp:0<y) (h:hasDyadicCross x y):x<y:=by
  by_contra! bad
  have comp:((3*x+1:ℕ):ℚ)/(3*y+1:ℕ) ≤ (x:ℚ)/y:=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    push_cast
    have z:(y:ℚ)≤x:=by exact_mod_cast bad
    linarith only [z]
  exact (not_lt_of_ge (Int.clog_mono_right (b:=2) (by positivity) comp)) h

private theorem cyclic_sum_int {a:ℕ} (f:ℕ → ℤ) (back:f a=f 0):
    ∑i∈Finset.range a,f (i+1)=∑i∈Finset.range a,f i := by
  have h:=(Finset.sum_range_succ f a).symm.trans (Finset.sum_range_succ' f a)
  rw [back] at h;omega

def crossingOut (a:ℕ) (x:ℕ → ℕ) (i:ℕ):ℕ:=
  ((Finset.range a).filter fun j=>hasDyadicCross (x i) (x j)).card

/-- On a primitive odd word, the common divisor of the odd count and
halving count costs at least g-1 DISTINCT oriented pairs exchanging a
dyadic order. The statement charges each ascending pair only once. -/
theorem orbit_crossing_budget {a b g:ℕ} (ap:0<a) (gp:0<g) (ga:g∣a) (gb:g∣b)
    (x e:ℕ → ℕ) (endpt:x a=x 0) (odd:∀i≤a,x i%2=1)
    (inj:∀i<a,∀j<a,x i=x j → i=j)
    (edges:∀i<a,3*x i+1=2^e i*x (i+1))
    (total:∑i∈Finset.range a,e i=b) :
    g ≤ 1+∑i∈Finset.range a,crossingOut a x i := by
  let H (i:ℕ):ℤ:=(x i).log2
  let M (i:ℕ):ℚ:=oddMantissa (x i)
  let R:=crossingRank a M
  let S (i:ℕ):ℤ:=∑j∈Finset.range a,dyadicCell (x i) (x j)
  let t (i:ℕ):ℤ:=(e i:ℤ)+H (i+1)-H i
  let C (i:ℕ):ℤ:=crossingOut a x i
  have pos (i:ℕ) (ia:i≤a):0<x i:=by have z:=odd i ia;omega
  have hr:H a=H 0:=by simp [H,endpt]
  have eb:∑i∈Finset.range a,(e i:ℤ)=b:=by exact_mod_cast total
  have tsum:∑i∈Finset.range a,t i=(b:ℤ):=by
    simp only [t,Finset.sum_sub_distrib,Finset.sum_add_distrib,eb,cyclic_sum_int H hr];ring
  have rback:R a=R 0:=by simp [R,crossingRank,M,endpt]
  have full:=crossingRank_full M (a:=a) (by
    intro i ia j ja eq;exact inj i ia j ja (oddMantissa_inj (odd i ia.le) (odd j ja.le) eq))
  have cost (i:ℕ)(ia:i≤a):S i=(a:ℤ)*H i-(∑j∈Finset.range a,H j)+R i:=by
    calc S i=∑j∈Finset.range a,(H i-H j+(if M j<M i then (1:ℤ) else 0)):=by
           apply Finset.sum_congr rfl;intro j hj
           exact dyadicCell_mantissa (pos i ia) (pos j (Finset.mem_range.mp hj).le)
         _=_:=by simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_boole,R,crossingRank]
  have id (i:ℕ)(ia:i<a):
      (∑j∈Finset.range a,(dyadicCell (3*x i+1) (3*x j+1)-dyadicCell (x i) (x j)))=
      (a:ℤ)*t i+R (i+1)-R i-b:=by
    have pull:(∑j∈Finset.range a,dyadicCell (3*x i+1) (3*x j+1))=
        (a:ℤ)*e i-b+S (i+1):=by
      calc _=∑j∈Finset.range a,((e i:ℤ)-e j+dyadicCell (x (i+1)) (x (j+1))):=by
             apply Finset.sum_congr rfl;intro j hj;let ja:=Finset.mem_range.mp hj
             exact dyadicCell_factor (pos _ (by omega)) (pos _ (by omega)) (edges i ia) (edges j ja)
           _=_:=by
             have rot:=cyclic_sum_int (a:=a) (fun j=>dyadicCell (x (i+1)) (x j)) (by rw [endpt])
             simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,
               nsmul_eq_mul,eb,rot,S]
    rw [Finset.sum_sub_distrib,pull]
    change (a:ℤ)*e i-b+S (i+1)-S i=_
    rw [cost _ (by omega),cost _ ia.le];dsimp [t];ring
  have price:=cyclic_rank_charge ap gp ga gb R t C rback full tsum
     (by intro i hi;exact Int.natCast_nonneg _) (by
       intro i ia;rw [←id i ia]
       change _≤((Finset.filter (fun j=>hasDyadicCross (x i) (x j)) (Finset.range a)).card:ℤ)
       rw [←Finset.sum_boole];apply Finset.sum_le_sum;intro j hj
       split_ifs with h
       · exact dyadicCell_rise_le_one (pos i ia.le) (pos j (Finset.mem_range.mp hj).le)
       · unfold hasDyadicCross at h;omega)
  change (g:ℤ)-1≤∑i∈Finset.range a,(crossingOut a x i:ℤ) at price
  have pp:(g:ℤ)≤1+(∑i∈Finset.range a,(crossingOut a x i:ℤ)):=by omega
  exact_mod_cast pp
end CollatzLib.CycleShape

namespace CollatzLib.CycleShape
open Collatz

theorem cell_le_neg_iff {x y:ℕ} (xp:0<x) (yp:0<y) (d:ℕ):
    dyadicCell x y≤-(d:ℤ) ↔ 2^d*x≤y:=by
  unfold dyadicCell
  rw [←Int.le_zpow_iff_clog_le (b:=2) (by decide) (by positivity),zpow_neg,zpow_natCast,
    inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast Iff.rfl

/-- Exact integer form: the larger word has the smaller one as a binary
prefix, with a strictly positive suffix smaller than one third of its
place value. This is more restrictive than closeness in log space. -/
theorem dyadicCross_prefix_iff {x y:ℕ} (ox:x%2=1) (oy:y%2=1):
    hasDyadicCross x y ↔ ∃d c:ℕ,3≤d ∧ 0<c ∧ y=2^d*x+c ∧ 3*c+1<2^d := by
  have xp:0<x:=by omega
  have yp:0<y:=by omega
  constructor
  · intro rise
    have xy:=cross_source_lt xp yp rise
    have nonpos:dyadicCell x y≤0:=by simpa using (cell_le_neg_iff xp yp 0).mpr (by simp;omega)
    let d:=(-dyadicCell x y).toNat
    have hh:dyadicCell x y=-(d:ℤ):=by dsimp [d];omega
    have low:= (cell_le_neg_iff xp yp d).mp hh.le
    have high:3*y+1<2^d*(3*x+1):=by
      by_contra! bad
      have v:=(cell_le_neg_iff (x:=3*x+1) (y:=3*y+1) (by omega) (by omega) d).mpr bad
      unfold hasDyadicCross at rise;omega
    have strict:2^d*x<y:=by
      rcases lt_or_eq_of_le low with done|eq
      · exact done
      · have p:2^d*x=2^0*y:=by simpa using eq
        have dd:=odd_lift_exp ox oy p
        rw [dd] at eq;simp at eq;omega
    let c:=y-2^d*x
    have eq:y=2^d*x+c:=by dsimp [c];omega
    have cp:0<c:=by dsimp [c];omega
    have lim:3*c+1<2^d:=by rw [eq] at high;nlinarith only [high]
    have big:3≤d:=by
      by_contra! no
      have b:=Nat.pow_le_pow_right (by decide : 0<2) (show d≤2 by omega)
      change 2^d≤4 at b;omega
    exact ⟨d,c,big,cp,eq,lim⟩
  · rintro ⟨d,c,_,_,eq,lim⟩
    have low:2^d*x≤y:=by omega
    have high:3*y+1<2^d*(3*x+1):=by rw [eq];nlinarith only [lim]
    have u:=(cell_le_neg_iff xp yp d).mpr low
    have v:¬dyadicCell (3*x+1) (3*y+1)≤-(d:ℤ):=fun z=>
      (not_le_of_gt high) ((cell_le_neg_iff (by omega) (by omega) d).mp z)
    unfold hasDyadicCross;omega

/-- Apply the cost to the exact odd rows of an ordinary primitive return;
there are no added rank, shape, order or width hypotheses. -/
theorem primitive_crossing_price {n k:ℕ} (odd:n%2=1) (kp:0<k) (ret:iterate k n=n)
    (first:∀s,0<s → s<k → iterate s n≠n):
    let a:=oddSteps (trace k n);let b:=halves (trace k n)
    a.gcd b ≤ 1+∑i∈Finset.range a,crossingOut a (fun j=>hopIter j n) i := by
  let a:=oddSteps (trace k n); let b:=halves (trace k n)
  obtain ⟨ap,back,time,prim⟩:=first_raw_hops odd kp ret first
  let x:=fun i=>hopIter i n
  let e:=fun i=>hopExp (x i)
  have next (i:ℕ):x (i+1)=hop (x i):=(hop_chain i 1 n).1
  have csum (m:ℕ):∑i∈Finset.range m,e i=hopTime m n:=by
    induction m with
    | zero=>simp [hopTime]
    | succ m ih=>rw [Finset.sum_range_succ,ih,(hop_chain m 1 n).2];simp [e,x,hopTime]
  have inj (i j:ℕ) (ia:i<a) (ja:j<a) (eq:x i=x j) : i=j:=by
    wlog ij:i≤j generalizing i j
    · exact (this j i ja ia eq.symm (by omega)).symm
    by_contra! ne
    have coll:x (i+(a-j))=n:=by
      dsimp [x] at eq ⊢
      rw [(hop_chain ..).1,eq,←(hop_chain ..).1,Nat.add_sub_of_le ja.le]
      exact back
    exact prim _ (by omega) (by omega) coll
  apply orbit_crossing_budget (b:=b) ap (Nat.gcd_pos_of_pos_left _ ap) (Nat.gcd_dvd_left ..)
    (Nat.gcd_dvd_right ..) x e back (fun i _=>(hop_bridge i n odd).2.2.1)
    (fun i hi j hj=>inj i j hi hj) (fun i _=>by rw [next];exact (hop_factor (x i)).1)
  exact (csum a).trans time
end CollatzLib.CycleShape
