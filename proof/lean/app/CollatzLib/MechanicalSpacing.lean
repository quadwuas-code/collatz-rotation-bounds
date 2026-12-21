import CollatzLib.GeometricPhase
import CollatzLib.SharpShadows
namespace CollatzLib.CycleShape

def mechJ (A B t i : ℕ) := (B*i+t)/A
def mechC (A B t : ℕ) := positionalNumerator (mechJ A B t) A

private theorem div_bump (d : ℕ) {A : ℕ} (ha : 0<A) :
    (d+1)/A = d/A+(if d%A=A-1 then 1 else 0) := by
  have e:=Nat.mod_add_div d A
  have sm:=Nat.mod_lt d ha
  have eq : d+1=(d%A+1)+A*(d/A) := by omega
  rw [eq,Nat.add_mul_div_left _ _ ha]
  by_cases hit : d%A=A-1
  · rw [if_pos hit,show d%A+1=A by omega,Nat.div_self ha];omega
  · rw [if_neg hit,Nat.div_eq_of_lt (by omega)];omega

private theorem phase_origin {A B t : ℕ} (ha : 0<A) (co : A.Coprime B) (ht:t<A) :
    ∃i<A, (B*i+t)%A=A-1 ∧ ∀j<A,(B*j+t)%A=A-1 → j=i := by
  let f (i:Fin A):Fin A:=⟨(B*i.val+t)%A,Nat.mod_lt _ ha⟩
  have inj : Function.Injective f := by
    intro i j h
    have hm : B*i.val+t ≡ B*j.val+t [MOD A] := congrArg Fin.val h
    have he : i.val≡j.val [MOD A]:=Nat.ModEq.cancel_left_of_coprime co.gcd_eq_one (Nat.ModEq.add_right_cancel' t hm)
    apply Fin.ext;change i.val%A=j.val%A at he
    rwa [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at he
  obtain ⟨i,hi⟩:=(Finite.injective_iff_surjective.mp inj) ⟨A-1,by omega⟩
  refine ⟨i.val,i.isLt,congrArg Fin.val hi,?_⟩
  intro j hj hh
  exact congrArg Fin.val (inj (show f ⟨j,hj⟩=f i by rw [hi];exact Fin.ext hh))

theorem mech_jump {A B t : ℕ} (ha : 0<A) (co : A.Coprime B) (ht : t+1<A) :
    ∃i<A, mechC A B (t+1)=mechC A B t+3^(A-1-i)*2^mechJ A B t i := by
  obtain ⟨i,hi,hit,uniq⟩:=phase_origin ha co (by omega : t<A)
  let T (j : ℕ):=3^(A-1-j)*2^mechJ A B t j
  have e (j : ℕ) (hj : j<A) :
      3^(A-1-j)*2^mechJ A B (t+1) j=T j+(if j=i then T j else 0) := by
    dsimp [T,mechJ];rw [←Nat.add_assoc,div_bump _ ha]
    by_cases h : j=i
    · subst j;simp [hit,pow_succ];ring
    · have miss : (B*j+t)%A≠A-1:=fun h0=>h (uniq j hj h0)
      simp [h,miss]
  refine ⟨i,hi,?_⟩
  dsimp only [mechC];rw [positional_sum,positional_sum]
  rw [Finset.sum_congr rfl (fun j hj=>e j (Finset.mem_range.mp hj)),Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr hi)]

private theorem mech_term_lower {A B : ℕ} (ha : 0<A) (gap : 3^A<2^B) (t i : ℕ) (hi : i<A) :
    3^A<6*(3^(A-1-i)*2^mechJ A B t i) := by
  let j:=mechJ A B t i
  have low : 3^i<2^(j+1) := by
    by_contra! le
    have exp : B*i<(j+1)*A := by
      have up:=Nat.lt_mul_div_succ (B*i+t) ha
      change B*i<(mechJ A B t i+1)*A
      dsimp [mechJ];nlinarith only [up,Nat.zero_le t]
    have lhs:=Nat.pow_lt_pow_right (by decide : 1<2) exp
    have rhs:=Nat.pow_le_pow_left le A
    rw [←pow_mul,←pow_mul] at rhs
    have l:=Nat.pow_le_pow_left gap.le i
    rw [←pow_mul,←pow_mul,Nat.mul_comm A i] at l
    omega
  rw [pow_succ] at low
  have prod:=Nat.mul_lt_mul_of_pos_left low (Nat.pow_pos (a:=3) (n:=A-1-i) (by decide))
  have ev : 3^(A-1-i)*3^i*3=3^A := by rw [←pow_add,←pow_succ,show A-1-i+i+1=A by omega]
  change 3^A<6*(3^(A-1-i)*2^j)
  nlinarith only [prod,ev]

/-- The rational odd phases in increasing order differ not merely by a
nonzero amount, but by more than V/(6D). -/
theorem mech_spacing {A B t : ℕ} (ha : 0<A) (co : A.Coprime B)
    (gap : 3^A<2^B) (ht : t+1<A) :
    3^A+6*mechC A B t < 6*mechC A B (t+1) := by
  obtain ⟨i,hi,e⟩:=mech_jump ha co ht
  have lb:=mech_term_lower ha gap t i hi;rw [e];omega

theorem mech_lowest {A B : ℕ} (ha : 0<A) (gap : 3^A<2^B) :
    A*3^A≤6*mechC A B 0 := by
  dsimp [mechC];rw [positional_sum,Finset.mul_sum]
  calc
    _ = ∑ _∈Finset.range A,3^A := by simp
    _ ≤ _ := Finset.sum_le_sum (fun i hi=>(mech_term_lower ha gap 0 i (Finset.mem_range.mp hi)).le)

private theorem shifted_num (J : ℕ→ℕ) (a : ℕ) :
    positionalNumerator J (a+1)=3^a*2^J 0+positionalNumerator (fun i=>J (i+1)) a := by
  induction a with
  | zero => simp [positionalNumerator]
  | succ a ih => rw [positionalNumerator,ih,positionalNumerator,pow_succ];ring

private theorem move_num (J : ℕ→ℕ) (h a : ℕ) :
    positionalNumerator (fun i=>h+J i) a=2^h*positionalNumerator J a := by
  induction a with
  | zero => simp [positionalNumerator]
  | succ a ih => rw [positionalNumerator,positionalNumerator,ih,pow_add];ring

/-- Transition between consecutive odd phases t -> (t+B) % A. The cleared
equation is an exact rational accelerated step, not a return in integers. -/
theorem mech_next {A B t : ℕ} (ha : 0<A) (ht : t<A) (gap : 3^A≤2^B) :
    2^((B+t)/A)*mechC A B ((B+t)%A)=3*mechC A B t+(2^B-3^A) := by
  let J:=mechJ A B t
  let h:=(B+t)/A
  let t':=(B+t)%A
  let K:=mechJ A B t'
  have eq : (fun i=>J (i+1))=(fun i=>h+K i) := by
    funext i;dsimp only [J,K,mechJ,h,t']
    have e:=Nat.mod_add_div (B+t) A
    have ew : B*(i+1)+t=(B*i+(B+t)%A)+A*((B+t)/A) := by rw [Nat.mul_add,mul_one];omega
    rw [ew,Nat.add_mul_div_left _ _ ha,Nat.add_comm]
  have z : J 0=0 := by simp [J,mechJ,Nat.div_eq_of_lt ht]
  have endv : J A=B := by dsimp [J,mechJ];rw [Nat.mul_comm B A,Nat.add_comm,Nat.add_mul_div_left _ _ ha,Nat.div_eq_of_lt ht,zero_add]
  have step:=shifted_num J A
  rw [eq,move_num,z,pow_zero,mul_one,positionalNumerator,endv] at step
  change 2^h*positionalNumerator K A=3*positionalNumerator J A+(2^B-3^A)
  omega
theorem mech_primitive_numerator {A B t : ℕ} (ha : 0<A) (hb : 0<B) (co : A.Coprime B)
    (gap : 3^A<2^B) (ht : t<A) : (mechC A B t).Coprime (2^B-3^A) := by
  let D:=2^B-3^A
  let P (j : ℕ):=decide (j<t)
  have J : mechJ A B t=liftedPlan A B P := by
    funext i;unfold mechJ liftedPlan P
    rw [Nat.add_div ha,Nat.div_eq_of_lt ht,add_zero,Nat.mod_eq_of_lt ht]
    have sm:=Nat.mod_lt (B*i) ha
    by_cases high : A≤B*i%A+t
    · simp [high,show A-1-B*i%A<t by omega]
    · simp [high,show ¬A-1-B*i%A<t by omega]
  obtain ⟨x,hx,hy⟩:=gap_phase co ha hb gap
  let z:=x.val
  have phase:=lift_phase ha hb co P z hx hy
  have sets : (Finset.range A).filter (fun j=>j<t)=Finset.range t := by ext j;simp;omega
  have sm : (∑ j∈Finset.range A,if P j then z^j else 0)=∑j∈Finset.range t,z^j := by
    simp only [P,decide_eq_true_eq];rw [←Finset.sum_filter,sets]
  have geom:=geom_sum_mul z t
  have prod : (z-1)*(mechC A B t :ZMod D)=z^((A-1)*(B-1))*z^t := by
    dsimp only [mechC];rw [J,phase,sm];linear_combination z^((A-1)*(B-1))*geom
  apply (ZMod.isUnit_iff_coprime _ _).mp
  apply isUnit_of_mul_isUnit_right (x:=z-1)
  rw [prod];exact (x.isUnit.pow _).mul (x.isUnit.pow _)

private theorem pn_even (J : ℕ→ℕ) (a : ℕ) (all_ : ∀i<a,0<J i) : 2∣positionalNumerator J a := by
  induction a with
  | zero => simp [positionalNumerator]
  | succ a ih =>
    rw [positionalNumerator];apply dvd_add
    · exact dvd_mul_of_dvd_right (ih (fun i hi=>all_ i (by omega))) _
    · exact dvd_pow_self _ (all_ a (by omega)).ne'

theorem mech_odd_numerator {A B t : ℕ} (ha : 0<A) (ht : t<A) (le : A≤B) :
    mechC A B t%2=1 := by
  let J:=mechJ A B t
  let k:=A-1
  have e : k+1=A := by dsimp [k];omega
  have step:=shifted_num J k
  have init : J 0=0 := by simp [J,mechJ,Nat.div_eq_of_lt ht]
  have ev:=pn_even (fun i=>J (i+1)) k (by
    intro i hi
    apply (Nat.le_div_iff_mul_le ha).mpr
    have big:=Nat.le_mul_of_pos_right B (Nat.zero_lt_succ i)
    change B≤B*(i+1) at big
    change 1*A≤B*(i+1)+t
    omega)
  have mod3 : 3^k%2=1 := by simpa only [Nat.ModEq,one_pow,show 1%2=1 by decide] using ((by decide : 3 ≡ 1 [MOD 2]).pow k)
  rw [e,init,pow_zero,mul_one] at step
  change positionalNumerator J A%2=1
  omega

private theorem qhalves (q k z : ℕ) : qIter q k (2^k*z)=z := by
  induction k with
  | zero => simp [qIter]
  | succ k ih =>
    have eq : 2^(k+1)*z=(2^k*z)*2 := by rw [pow_succ];ring
    rw [eq,qIter];have eve : ((2^k*z)*2)%2=0 := by simp
    rw [qStep,if_pos eve,Nat.mul_div_cancel _ (by decide : 0<2),ih]

/-- A single explicit family has genuinely coprime rational denominators,
arbitrarily large minimum, and arbitrarily widely spaced distinct odd
numerators (after normalizing by D). Merely packing distinct values on
the positive line cannot remove this family. -/
theorem spaced_rational_cycles (M R : ℕ) (hm : 0<M) :
    ∃ A B : ℕ, R<A ∧ A.Coprime B ∧ 3^A<2^B ∧
      let D:=2^B-3^A
      1<D ∧ D.Coprime M ∧ R*D<mechC A B 0 ∧
      (∀ t, t+1<A → mechC A B t+R*D<mechC A B (t+1)) ∧
      (∀t<A, (mechC A B t).Coprime D ∧ mechC A B t%2=1 ∧
        qIter D ((B+t)/A+1) (mechC A B t)=mechC A B ((B+t)%A)) := by
  obtain ⟨A,B,high,co,gap,blind,close⟩:=primitive_tight_blind_counts M (R+2) (6*R+1) hm
  let D:=2^B-3^A
  have ha : 0<A := by omega
  have ab : A<B := by
    by_contra! le
    have small:=(Nat.pow_le_pow_right (by decide : 0<2) le).trans (Nat.pow_le_pow_left (by decide : 2≤3) A)
    omega
  have dp : 0<D := Nat.sub_pos_of_lt gap
  have d2 : 1<D := by
    by_contra! le
    have eq : 2^B=3^A+1 := by dsimp only [D] at *;omega
    have :=gap_one_counts ha eq;omega
  have close' : 6*(R*D)<3^A := by change (6*R+1)*D<3^A at close;nlinarith only [close,dp]
  refine ⟨A,B,by omega,co,gap,d2,blind,?_,?_,?_⟩
  · have lb:=mech_lowest ha gap
    have v:=Nat.le_mul_of_pos_left (3^A) ha
    change R*D<mechC A B 0;omega
  · intro t ht
    have sp:=mech_spacing ha co gap ht
    change mechC A B t+R*D<mechC A B (t+1);omega
  · intro t ht
    have odd:=mech_odd_numerator ha ht ab.le
    refine ⟨mech_primitive_numerator ha (by omega) co gap ht,odd,?_⟩
    have nx:=mech_next ha ht gap.le
    change 2^((B+t)/A)*mechC A B ((B+t)%A)=3*mechC A B t+D at nx
    change qIter D ((B+t)/A+1) (mechC A B t)=_
    rw [qIter,qStep,if_neg (by omega : mechC A B t%2≠0),←nx,qhalves]

end CollatzLib.CycleShape
