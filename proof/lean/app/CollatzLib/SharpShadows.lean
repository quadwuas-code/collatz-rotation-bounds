import CollatzLib.TightRays
import CollatzLib.RepeatedShadows
namespace CollatzLib.CycleShape
open Collatz

theorem primitive_q_of_counts {q k y : ℕ} (hk : 0<k) (ret : qIter q k y=y)
    (cop : Nat.Coprime (oddSteps (qTrace q k y)) (halves (qTrace q k y))) :
    ∀ i, 0 < i → i<k → qIter q i y≠y := by
  have exists_ : ∃ t : ℕ, 0<t ∧ qIter q t y=y := ⟨k,hk,ret⟩
  let d:=Nat.find exists_
  obtain ⟨dp,dc⟩:=Nat.find_spec exists_
  change 0<d at dp;change qIter q d y=y at dc
  have last : qIter q (k%d) y=y := by
    have m:=Nat.mod_add_div k d
    rw [Nat.add_comm,Nat.mul_comm] at m
    rw [←m,(q_add q _ _ y).2,(q_period_repeats dc (k/d)).2] at ret
    exact ret
  have rem : k%d=0 := by
    by_contra ne
    exact Nat.find_min exists_ (Nat.mod_lt k dp) ⟨Nat.pos_of_ne_zero ne,last⟩
  let f:=k/d
  have eq : f*d=k := by
    have h:=Nat.mod_add_div k d; rw [rem,zero_add,Nat.mul_comm] at h;exact h
  have tr:=(q_period_repeats dc f).1
  rw [eq] at tr
  obtain ⟨oa,hb⟩:=repeated_counts (qTrace q d y) f
  have od : f ∣ oddSteps (qTrace q k y) := ⟨_,by rw [tr,oa]⟩
  have de : f ∣ halves (qTrace q k y) := ⟨_,by rw [tr,hb]⟩
  have one : f=1 := Nat.dvd_one.mp (cop.gcd_eq_one ▸ Nat.dvd_gcd od de)
  rw [one,one_mul] at eq
  intro i hi hik hit
  exact Nat.find_min exists_ (by simpa [eq] using hik : i<d) ⟨hi,hit⟩

theorem plan_upper (e : Bool) (a : ℕ) :
    3*positionalNumerator (posPlan e) a≤a*3^a := by
  induction a with
  | zero => simp [positionalNumerator]
  | succ a ih =>
    have h:=(posPlan_bounds e a).1
    simp only [positionalNumerator,pow_succ]
    nlinarith only [ih,h]

private theorem lower_offset : ∀ w : List Bool, 0<oddSteps w → 3^oddSteps w≤3*offset w
  | [],hp => False.elim (by change 0<0 at hp;omega)
  | false::w,hp => by
    have hh:=lower_offset w hp
    simp only [oddSteps,offset_even];omega
  | true::w,_ => by simp only [oddSteps,offset_odd,pow_succ];omega

theorem rational_minimum {k D y : ℕ} (ret : qIter D k y=y)
    (eq : D=2^halves (qTrace D k y)-3^oddSteps (qTrace D k y))
    (pos : 0<D) (odd : 0<oddSteps (qTrace D k y)) :
    ∀i, i≤k → 3^oddSteps (qTrace D k y)≤3*qIter D i y := by
  intro i hi
  let z:=qIter D i y
  let w:=qTrace D k y
  let w':=qTrace D k z
  have back : qIter D (k-i) z=y := by dsimp [z];rw [←(q_add _ _ _ _).2,Nat.add_sub_of_le hi,ret]
  have cc : qIter D k z=z := by
    dsimp [z];rw [←(q_add _ _ _ _).2,Nat.add_comm,(q_add _ _ _ _).2,ret]
  have left : w=qTrace D i y++qTrace D (k-i) z := by rw [←(q_add _ _ _ _).1,Nat.add_sub_of_le hi]
  have right : w'=qTrace D (k-i) z++qTrace D i y := by
    have h:=(q_add D (k-i) i z).1;rwa [Nat.sub_add_cancel hi,back] at h
  have oa : oddSteps w'=oddSteps w := by rw [left,right,odd_append,odd_append,Nat.add_comm]
  have hb : halves w'=halves w := by rw [left,right,halves_append,halves_append,Nat.add_comm]
  have aff:=numerator_q D k z
  change 2^halves w'*qIter D k z=3^oddSteps w'*z+D*offset w' at aff
  rw [oa,hb,cc] at aff
  have iden : 2^halves w=3^oddSteps w+D := by change D=2^halves w-3^oddSteps w at eq;omega
  rw [iden,Nat.add_mul] at aff
  have zz : z=offset w' := (Nat.mul_left_cancel (n:=D) pos (Nat.add_left_cancel aff))
  have lb:=lower_offset w' (by rwa [oa])
  change 3^oddSteps w≤3*z
  rwa [oa,←zz] at lb

/-- A nonintegral primitive rational cycle can simultaneously satisfy
arbitrary fixed modular, minimum, period, relative-gap and repeated integer
shadow tests. The shadow ends lower, not at its start. -/
theorem sharp_shadow (M R E : ℕ) (hm : 0<M) :
    ∃ w : List Bool,
      let A:=oddSteps w
      let B:=halves w
      let D:=2^B-3^A
      Separated w ∧ R<A ∧ A.Coprime B ∧ 3^A<2^B ∧ E*D<3^A ∧ D.Coprime M ∧
      ¬(D∣offset w) ∧ R*D<offset w ∧ 3*offset w≤A*3^A ∧
      (∀i≤w.length,R*D<qIter D i (offset w)) ∧
      qTrace D w.length (offset w)=w ∧ qIter D w.length (offset w)=offset w ∧
      (∀i,0 < i → i<w.length → qIter D i (offset w)≠offset w) ∧
      (∀r,0<r → ∀N,∃n,N<n ∧ trace (r*w.length) n=(List.replicate r w).flatten ∧
         (∀j≤r, iterate (j*w.length) n≡n [MOD M]) ∧ iterate (r*w.length) n<n) := by
  obtain ⟨a,b,high,co,gap,blind,close⟩:=primitive_tight_blind_counts M (12*(R+1)+3) (E+3*R+1) hm
  have ha : 0<a := by omega
  have hb : 0<b := by
    by_contra! zero
    have bz:b=0:=by omega
    rw [bz,pow_zero] at gap;exact (not_lt_of_ge (Nat.one_le_pow _ _ (by decide))) gap
  obtain ⟨e,hbad⟩:=exists_nonintegral_plan (by omega : 3≤a) gap
  let J:=endPlan e a b
  let w:=scheduleWord J a
  let D:=2^b-3^a
  have dp : 0<D:=Nat.sub_pos_of_lt gap
  have hj0 : J 0=0 := by dsimp [J,endPlan];rw [if_pos ha];cases e <;> decide
  have hjend : J a=b := by simp [J,endPlan]
  have inc (i : ℕ) (hi : i<a) : J i<J (i+1) := by
    dsimp [J,endPlan];rw [if_pos hi];split
    · exact posPlan_rises _ _
    · exact schedule_positive gap e hi
  obtain ⟨oa,he,off⟩:=schedule_data J hj0 (endPlan_step gap e) a
  change oddSteps w=a at oa;change halves w=J a at he
  rw [hjend] at he
  have pn:=endPlan_numerator e a b a le_rfl
  change positionalNumerator J a=_ at pn
  change offset w=positionalNumerator J a at off
  rw [pn] at off
  have Dodd : D%2=1 := by
    have hh:=Nat.prime_two.coprime_iff_not_dvd.mp (gap_coprime ha hb gap).1.symm
    change ¬2∣D at hh;omega
  have hg : 3^oddSteps w<2^halves w := by rwa [oa,he]
  obtain ⟨qt,qp⟩:=rational_word_realization w (separated_schedule inc) hg.le
  rw [oa,he] at qt qp
  change qTrace D w.length (offset w)=w at qt
  change qIter D w.length (offset w)=offset w at qp
  have hl : 0<w.length := by by_contra! z;have zz:w=[]:=List.length_eq_zero_iff.mp (by omega);rw [zz] at oa;simp [oddSteps] at oa;omega
  have cop : (oddSteps (qTrace D w.length (offset w))).Coprime (halves (qTrace D w.length (offset w))) := by rwa [qt,oa,he]
  refine ⟨w,?_⟩
  dsimp only
  rw [oa,he]
  refine ⟨separated_schedule inc,by omega,co,gap,?_,blind,by rwa [off],?_,?_,?_,qt,qp,primitive_q_of_counts hl qp cop,?_⟩
  · simp only [Nat.add_mul,one_mul] at close;omega
  · rw [off]
    have low : D<3^a := by change (E+3*R+1)*D<3^a at close;simp only [Nat.add_mul,one_mul] at close;omega
    have coeff : 12*R<a := by omega
    have up:=Nat.mul_le_mul_left R low.le
    have down:=Nat.mul_lt_mul_of_pos_right coeff (Nat.pow_pos (a:=3) (n:=a) (by decide))
    have volume:=plan_volume e a
    change R*D<positionalNumerator (posPlan e) a
    nlinarith only [up,down,volume]
  · rw [off];exact plan_upper e a
  · intro i hi
    have lb:=rational_minimum qp (by rw [qt,oa,he]) dp (by rw [qt,oa];exact ha) i hi
    rw [qt,oa] at lb
    change (E+3*R+1)*D<3^a at close
    nlinarith only [lb,close,Nat.zero_le (E*D),Nat.zero_le D]
  · intro r hr N
    have tight : 3^oddSteps (qTrace D w.length (offset w))<2^halves (qTrace D w.length (offset w)) := by rwa [qt]
    simpa only [qt] using repeated_shadow hm dp Dodd blind hl qp tight hr N
end CollatzLib.CycleShape
