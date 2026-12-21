import CollatzLib.ResonantCrossings
namespace CollatzLib.CycleShape
open Collatz

/-- Integer powers suffice; no algebraic irrationality assumption is
used in this centered lift. -/
noncomputable def centeredLift (a b n i:ℕ):ℚ:=
  (liftAt i n:ℚ)^a/2^(b*i)

theorem centered_period {a b n:ℕ} (back:hopIter a n=n) (time:hopTime a n=b) (i:ℕ):
    centeredLift a b n (i+a)=centeredLift a b n i:=by
  have l:liftAt (i+a) n=2^b*liftAt i n:=by
    rw [Nat.add_comm,lift_chain,back,time]
  simp only [centeredLift,l,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,←pow_mul,Nat.mul_add,pow_add]
  field_simp

theorem centered_eq_odd {a b n i j:ℕ} (ap:0<a) (odd:n%2=1)
    (eq:centeredLift a b n i=centeredLift a b n j):
    hopIter i n=hopIter j n:=by
  unfold centeredLift at eq
  have rat:= (div_eq_div_iff (by positivity) (by positivity)).mp eq
  have nat:(liftAt i n)^a*2^(b*j)=(liftAt j n)^a*2^(b*i):=by exact_mod_cast rat
  let u:=hopIter i n;let v:=hopIter j n
  have h:2^(hopTime i n*a+b*j)*u^a=2^(hopTime j n*a+b*i)*v^a:=by
    simp only [liftAt,mul_pow,←pow_mul] at nat
    simp only [pow_add];dsimp [u,v];nlinarith only [nat]
  have ou:u^a%2=1:=by rw [Nat.pow_mod,(hop_bridge i n odd).2.2.1];simp
  have ov:v^a%2=1:=by rw [Nat.pow_mod,(hop_bridge j n odd).2.2.1];simp
  have exp:=odd_lift_exp ou ov h
  rw [exp] at h
  have e:=Nat.mul_left_cancel (Nat.two_pow_pos _) h
  exact Nat.pow_left_injective ap.ne' e

private theorem no_lag_same {a n s:ℕ} (odd:n%2=1) (back:hopIter a n=n)
    (first:∀u,0<u → u<a → hopIter u n≠n) (sp:0<s) (sa:s<a) (i:ℕ):
    hopIter i n≠hopIter (i+s) n:=by
  intro eq
  rw [Nat.add_comm i s,(hop_chain s i n).1] at eq
  have per:ShortPeriodic n:=by
    refine ⟨hopTime a n,?_,(hop_bridge a n odd).1.trans back⟩
    have m:=(hop_bridge a n odd).2.2.2;omega
  have perS:ShortPeriodic (hopIter s n):=by
    rw [←(hop_bridge s n odd).1]
    obtain ⟨k,kp,ret⟩:=per
    refine ⟨k,kp,?_⟩
    rw [←(short_add _ _ _).1,Nat.add_comm,(short_add _ _ _).1,ret]
  exact first s sp sa (hop_inj_periodic perS per (hop_bridge s n odd).2.2.1 odd eq.symm)

private theorem cyclic_mod_val {T:Type*} {a:ℕ} (P:ℕ→T) (per:∀i,P (i+a)=P i) (i:ℕ):
    P (i%a)=P i:=by
  have jump(k p:ℕ):P (p+k*a)=P p:=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [Nat.succ_mul,←Nat.add_assoc,per,ih]
  have e:i%a+(i/a)*a=i:=by rw [Nat.mul_comm,Nat.mod_add_div]
  have v:=jump (i/a) (i%a);rw [e] at v;exact v.symm

/-- In a finite cyclic ranking, each fixed lag with no ties changes from
above to below as well as the other way. -/
theorem cyclic_lag_downcross {a s:ℕ} (ap:0<a) (P:ℕ → ℚ)
    (per:∀i,P (i+a)=P i) (ne:∀i,P i≠P (i+s)):
    ∃i<a,P i<P (i+s) ∧ P (i+s+1)<P (i+1):=by
  classical
  let V:Finset ℚ:=(Finset.range a).image P
  have vnon:V.Nonempty:=⟨P 0,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr ap,rfl⟩⟩
  have belongs (j:ℕ):P j∈V:=by
    refine Finset.mem_image.mpr ⟨j%a,Finset.mem_range.mpr (Nat.mod_lt _ ap),cyclic_mod_val P per j⟩
  obtain ⟨lo,lom,hl⟩:=Finset.mem_image.mp (V.min'_mem vnon)
  obtain ⟨hi,him,hh⟩:=Finset.mem_image.mp (V.max'_mem vnon)
  have small:P lo<P (lo+s):=lt_of_le_of_ne (hl ▸ Finset.min'_le _ _ (belongs (lo+s))) (ne lo)
  have large:P (hi+s)<P hi:=lt_of_le_of_ne (hh ▸ Finset.le_max' _ _ (belongs (hi+s))) (ne hi).symm
  by_contra! no
  have next (i:ℕ) (low:P i<P (i+s)):P (i+1)<P (i+1+s):=by
    let j:=i%a
    have just:j<a:=Nat.mod_lt _ ap
    have shift (u:ℕ):P (j+u)=P (i+u):=by
      rw [←cyclic_mod_val P per (j+u),←cyclic_mod_val P per (i+u)]
      dsimp [j];rw [Nat.mod_add_mod]
    have left:P j=P i:=cyclic_mod_val P per i
    have start:P j<P (j+s):=by rw [left,shift s];exact low
    have ret:=no j just start
    rw [Nat.add_assoc,shift,shift] at ret
    exact lt_of_le_of_ne (by simpa only [Nat.add_right_comm,Nat.add_assoc,Nat.add_comm s 1] using ret) (ne (i+1))
  have prop(k:ℕ):P (lo+k)<P (lo+k+s):=by
    induction k with
    | zero=>simpa using small
    | succ k ih=>exact next (lo+k) ih
  have un:lo≤lo*a:=Nat.le_mul_of_pos_right lo ap
  have q:lo+(lo*a-lo+hi)=hi+lo*a:=by omega
  have done:=prop (lo*a-lo+hi);rw [q] at done
  have e1:P (hi+lo*a)=P hi:=by rw [←cyclic_mod_val P per (hi+lo*a),Nat.add_mul_mod_self_right,cyclic_mod_val P per]
  have e2:P (hi+lo*a+s)=P (hi+s):=by
    rw [show hi+lo*a+s=(hi+s)+lo*a by omega,←cyclic_mod_val P per ((hi+s)+lo*a),
        Nat.add_mul_mod_self_right,cyclic_mod_val P per]
  rw [e1,e2] at done;exact (not_lt_of_gt large) done

end CollatzLib.CycleShape

namespace CollatzLib.CycleShape
open Collatz

-- Cancel the common lift and the common accumulated mean exactly.
private theorem scale_compare {i s a b h z x y:ℕ}:
    ( ((2^z*x:ℕ):ℚ)^a/2^(b*i) < ((2^(z+h)*y:ℕ):ℚ)^a/2^(b*(i+s)) ) ↔
     2^(b*s)*x^a<2^(a*h)*y^a:=by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have eqN:((2^z*x)^a*2^(b*(i+s))<(2^(z+h)*y)^a*2^(b*i)) ↔
      2^(b*s)*x^a<2^(a*h)*y^a:=by
    let K:ℕ:=(2^z)^a*2^(b*i)
    have kp:0<K:=by dsimp [K];positivity
    have l:(2^z*x)^a*2^(b*(i+s))=K*(2^(b*s)*x^a):=by
      dsimp [K];rw [Nat.mul_add,pow_add,mul_pow];ring
    have r:(2^(z+h)*y)^a*2^(b*i)=K*(2^(a*h)*y^a):=by
      dsimp [K];rw [pow_add,mul_pow,mul_pow,←pow_mul (2:ℕ) h a,Nat.mul_comm h a];ring
    rw [l,r,Nat.mul_lt_mul_left kp]
  exact_mod_cast eqN

private theorem scale_compare_rev {i s a b h z x y:ℕ}:
    ( ((2^(z+h)*y:ℕ):ℚ)^a/2^(b*(i+s)) < ((2^z*x:ℕ):ℚ)^a/2^(b*i)) ↔
     2^(a*h)*y^a<2^(b*s)*x^a:=by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have eqN:((2^(z+h)*y)^a*2^(b*i)<(2^z*x)^a*2^(b*(i+s))) ↔
      2^(a*h)*y^a<2^(b*s)*x^a:=by
    let K:ℕ:=(2^z)^a*2^(b*i)
    have kp:0<K:=by dsimp [K];positivity
    have l:(2^z*x)^a*2^(b*(i+s))=K*(2^(b*s)*x^a):=by
      dsimp [K];rw [Nat.mul_add,pow_add,mul_pow];ring
    have r:(2^(z+h)*y)^a*2^(b*i)=K*(2^(a*h)*y^a):=by
      dsimp [K];rw [pow_add,mul_pow,mul_pow,←pow_mul (2:ℕ) h a,Nat.mul_comm h a];ring
    rw [l,r,Nat.mul_lt_mul_left kp]
  exact_mod_cast eqN

private theorem lift_next_step (i n:ℕ):liftAt (i+1) n=2^hopTime i n*(3*hopIter i n+1):=by
  rw [lift_chain];congr 1
  change 2^(hopExp (hopIter i n)+0)*hop (hopIter i n)=3*hopIter i n+1
  simpa using (hop_factor (hopIter i n)).1.symm

/-- Any centered rank reversal gives an exact integer-power bracket. -/
theorem fractional_bracket_of_reversal {a b s n i:ℕ} (odd:n%2=1)
    (lo:centeredLift a b n i < centeredLift a b n (i+s))
    (hi:centeredLift a b n (i+s+1) < centeredLift a b n (i+1)):
    let x:=hopIter i n;let y:=hopIter (i+s) n;let h:=hopTime s x
    ∃D:ℕ,0<D ∧ a*h+D=b*s ∧ x<y ∧ 2^D*x^a<y^a ∧
             (3*y+1)^a<2^D*(3*x+1)^a:=by
  let x:=hopIter i n
  let y:=hopIter (i+s) n
  let h:=hopTime s x
  have ht:hopTime (i+s) n=hopTime i n+h:=(hop_chain i s n).2
  have one:2^(b*s)*x^a<2^(a*h)*y^a:=by
    apply (scale_compare (i:=i) (z:=hopTime i n)).mp
    change ((liftAt i n:ℕ):ℚ)^a/2^(b*i)<_
    change centeredLift a b n i < centeredLift a b n (i+s) at lo
    simpa only [centeredLift,liftAt,ht,x,y] using lo
  have two:2^(a*h)*(3*y+1)^a<2^(b*s)*(3*x+1)^a:=by
    apply (scale_compare_rev (i:=i+1) (z:=hopTime i n)).mp
    change centeredLift a b n (i+s+1)<centeredLift a b n (i+1) at hi
    unfold centeredLift at hi
    rw [lift_next_step,lift_next_step,ht] at hi
    simpa only [x,y,show i+s+1=i+1+s by omega] using hi
  have xy:x<y:=by
    by_contra! yx
    have posx:0<x:=by have z:=(hop_bridge i n odd).2.2.1;change x%2=1 at z;omega
    have posy:0<y:=by have z:=(hop_bridge (i+s) n odd).2.2.1;change y%2=1 at z;omega
    have rat:(3*x+1)*y≤(3*y+1)*x:=by nlinarith only [yx]
    have p:=Nat.pow_le_pow_left rat a
    rw [mul_pow,mul_pow] at p
    have z1:=Nat.mul_lt_mul_of_pos_right one (show 0<(3*y+1)^a by positivity)
    have z2:=Nat.mul_lt_mul_of_pos_right two (show 0<y^a by positivity)
    have z3:=Nat.mul_le_mul_left (2^(b*s)) p
    nlinarith only [z1,z2,z3]
  have q:a*h<b*s:=by
    by_contra! bnd
    have t1:=Nat.pow_le_pow_right (by decide : 0<2) bnd
    have t2:=Nat.pow_le_pow_left (show 3*x+1≤3*y+1 by omega) a
    exact (not_le_of_gt two) (Nat.mul_le_mul t1 t2)
  let D:=b*s-a*h
  have eq:a*h+D=b*s:=by dsimp [D];omega
  rw [←eq,pow_add,Nat.mul_assoc,Nat.mul_lt_mul_left (Nat.two_pow_pos _)] at one two
  exact ⟨D,by dsimp [D];omega,eq,xy,one,two⟩


/-- No count-coprimality / exact integer resonance is needed. For every
proper temporal lag s the smaller endpoint x and the larger endpoint y
strictly bracket a prescribed algebraic octave with bounds y/x and
(3y+1)/(3x+1). All inequalities are stated over natural numbers. -/
theorem all_lag_crossing {a b s n:ℕ} (ap:0<a) (sp:0<s) (sa:s<a)
    (odd:n%2=1) (back:hopIter a n=n) (endTime:hopTime a n=b)
    (first:∀u,0<u → u<a → hopIter u n≠n):
    ∃i<a, let x:=hopIter i n;let y:=hopIter (i+s) n;let h:=hopTime s x
          ∃D:ℕ,0<D ∧ a*h+D=b*s ∧ x<y ∧ 2^D*x^a<y^a ∧
             (3*y+1)^a<2^D*(3*x+1)^a:=by
  let P:=centeredLift a b n
  have ne(i:ℕ):P i≠P (i+s):=by
    intro eq;exact no_lag_same odd back first sp sa i (centered_eq_odd ap odd eq)
  obtain ⟨i,ia,lo,hi⟩:=cyclic_lag_downcross ap P (centered_period back endTime) ne
  exact ⟨i,ia,fractional_bracket_of_reversal odd lo hi⟩

end CollatzLib.CycleShape

namespace CollatzLib.CycleShape
open Collatz

private theorem cycle_sumQ {a:ℕ} (P:ℕ → ℕ) (per:P a=P 0):
    ∑i∈Finset.range a,P (i+1)=∑i∈Finset.range a,P i:=by
  have h:=(Finset.sum_range_succ P a).symm.trans (Finset.sum_range_succ' P a)
  rw [per] at h;omega

/-- When the centered value of vertex zero rises, it passes another
vertex. Distinctness is needed here: taking i fixed matters. -/
theorem first_rank_rise_cross {a:ℕ} (ap:0<a) (P:ℕ → ℚ)
    (per:P a=P 0) (inj:∀i<a,∀j<a,P i=P j → i=j)
    (up:P 0<P 1) :
    ∃j<a,0<j ∧ P 0<P j ∧ P (j+1)<P 1:=by
  classical
  let L:Finset ℕ:=(Finset.range a).filter fun j=>P j<P 0
  let U:Finset ℕ:=(Finset.range a).filter fun j=>P j<P 1
  let V:Finset ℕ:=(Finset.range a).filter fun j=>P (j+1)<P 1
  have sub:L ⊆ U:=by
    intro j h;obtain ⟨ja,jp⟩:=Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨ja,jp.trans up⟩
  have lt:L.card<U.card:=by
    apply Finset.card_lt_card;apply Finset.ssubset_iff_subset_ne.mpr;refine ⟨sub,?_⟩
    intro eq
    have mem:0∈U:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ap,up⟩
    rw [←eq] at mem;exact lt_irrefl _ (Finset.mem_filter.mp mem).2
  have vu:V.card=U.card:=by
    unfold V U;rw [Finset.card_filter,Finset.card_filter]
    apply cycle_sumQ (fun j=>if P j<P 1 then 1 else 0)
    rw [per]
  by_contra! no
  have vl:V ⊆ L:=by
    intro j hj;rcases Finset.mem_filter.mp hj with ⟨ja,hi⟩
    have q:j<a:=Finset.mem_range.mp ja
    have jp:0<j:=by
      by_contra! h
      have z:j=0:=by omega
      subst j
      exact lt_irrefl _ hi
    have le:P j≤P 0:=by by_contra! h;exact (not_lt_of_ge (no _ q jp h)) hi
    have ne:P j≠P 0:=by intro eq;have:=inj j q 0 ap eq;omega
    exact Finset.mem_filter.mpr ⟨ja,lt_of_le_of_ne le ne⟩
  have:=Finset.card_le_card vl;omega

/-- At the actual minimum, the anchored comparison is unavoidable even
if the odd and halving counts are coprime; it is not merely somewhere
else on the circle. -/
theorem minimum_fractional_cross {a b n:ℕ} (ap:1<a) (odd:n%2=1) (back:hopIter a n=n)
    (time:hopTime a n=b) (first:∀u,0<u → u<a → hopIter u n≠n)
    (floor:∀i<a,n≤hopIter i n):
    ∃s<a,0<s ∧ let y:=hopIter s n;let h:=hopTime s n
              ∃D:ℕ,0<D ∧ a*h+D=b*s ∧ n<y ∧ 2^D*n^a<y^a ∧
                  (3*y+1)^a<2^D*(3*n+1)^a:=by
  let P:=centeredLift a b n
  have per:P a=P 0:=by simpa using centered_period back time 0
  have pos:0<n:=by omega
  have hi (i:ℕ) (ia:i<a):n≤hopIter i n:=floor i ia
  have ratio (i:ℕ) (ia:i<a): P (i+1)/P i ≤ P 1/P 0:=by
    have xp:0<hopIter i n:=by have z:=(hop_bridge i n odd).2.2.1;omega
    have fp:0<(hopIter i n:ℚ):=by exact_mod_cast xp
    have np:0<(n:ℚ):=by exact_mod_cast pos
    have bound:(3*(hopIter i n:ℚ)+1)/(hopIter i n:ℚ) ≤ (3*(n:ℚ)+1)/(n:ℚ):=by
      apply (div_le_div_iff₀ fp np).mpr
      have ll:(n:ℚ)≤hopIter i n:=by exact_mod_cast hi i ia
      linarith only [ll]
    have rr (j:ℕ) (p:0<hopIter j n):
        P (j+1)/P j=(((3*(hopIter j n:ℚ)+1)/(hopIter j n:ℚ))^a)/2^b:=by
      dsimp only [P,centeredLift]
      rw [lift_next_step,Nat.mul_add b j 1,pow_add]
      simp only [liftAt,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow,mul_pow,
        div_pow,Nat.mul_one]
      field_simp
    rw [rr i xp,show P 1/P 0=P (0+1)/P 0 by rfl,rr 0 (by simpa [hopIter] using pos)]
    simp only [hopIter];exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) bound _) (by positivity)
  have ppos(i:ℕ):0<P i:=by
    have hp:0<hopIter i n:=by have z:=(hop_bridge i n odd).2.2.1;omega
    dsimp [P,centeredLift,liftAt];positivity
  have pinj(i:ℕ)(ia:i<a)(j:ℕ)(ja:j<a)(eq:P i=P j):i=j:=by
    wlog ij:i≤j generalizing i j
    · exact (this j ja i ia eq.symm (by omega)).symm
    by_contra! neq
    have h:=centered_eq_odd (show 0<a by omega) odd eq
    have bad:=no_lag_same odd back first (show 0<j-i by omega) (show j-i<a by omega) i
    rw [Nat.add_sub_of_le ij] at bad
    exact bad h
  have rise:P 0<P 1:=by
    by_contra! no
    have bound:P 1/P 0≤1:=(div_le_one (ppos 0)).mpr no
    have drops(i:ℕ)(ia:i<a):P (i+1)≤P i:=(div_le_one (ppos i)).mp ((ratio i ia).trans bound)
    have reach(j:ℕ)(j1:1≤j)(ja:j≤a):P j≤P 1:=by
      induction j,j1 using Nat.le_induction with
      | base=>rfl
      | succ j _ ih=>exact (drops j (by omega)).trans (ih (by omega))
    have le: P a≤P 1:=reach a (by omega) le_rfl
    rw [per] at le
    have eq:=le_antisymm le no
    have z:=pinj 0 (by omega) 1 ap eq;omega
  obtain ⟨s,sa,sp,l,r⟩:=first_rank_rise_cross (by omega:0<a) P per pinj rise
  have out:=fractional_bracket_of_reversal (a:=a) (b:=b) (s:=s) (i:=0) odd
    (by simpa [P] using l) (by simpa [P] using r)
  exact ⟨s,sa,sp,by simpa [hopIter] using out⟩

end CollatzLib.CycleShape
