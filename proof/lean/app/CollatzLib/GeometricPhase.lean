import CollatzLib.NonintegralWordLifting
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Intervals

namespace CollatzLib.CycleShape

/-- Because the reduced counts are coprime, two multiplicative signals
satisfying u^B=v^A have a common phase with x^A=u and x^B=v. -/
theorem common_phase {G : Type*} [CommGroup G] {u v : G} {A B : ℕ}
    (hc : A.Coprime B) (h : u^B=v^A) : ∃ x : G, x^A=u ∧ x^B=v := by
  let s:=Nat.gcdA A B
  let t:=Nat.gcdB A B
  have bez : s*(A:ℤ)+(B:ℤ)*t=1 := by
    have he:= Nat.gcd_eq_gcd_ab A B
    rw [hc.gcd_eq_one] at he
    dsimp [s,t];rw [mul_comm (Nat.gcdA A B)];exact he.symm
  use u^s*v^t
  constructor
  · have hv : (v^t)^A = u^((B:ℤ)*t) := calc
      _ = v^(t*(A:ℤ)) := by rw [zpow_mul,zpow_natCast]
      _ = (v^A)^t := by rw [mul_comm,zpow_mul,zpow_natCast]
      _ = _ := by rw [←h,zpow_mul,zpow_natCast]
    rw [mul_pow,hv,←zpow_natCast (u^s) A,←zpow_mul,←zpow_add,bez,zpow_one]
  · have hu : (u^s)^B = v^((A:ℤ)*s) := calc
      _ = u^(s*(B:ℤ)) := by rw [zpow_mul,zpow_natCast]
      _ = (u^B)^s := by rw [mul_comm,zpow_mul,zpow_natCast]
      _ = _ := by rw [h,zpow_mul,zpow_natCast]
    rw [mul_pow,hu,←zpow_natCast (v^t) B,←zpow_mul,←zpow_add]
    rw [show (A:ℤ)*s+t*(B:ℤ)=1 by simpa only [mul_comm s (A:ℤ),mul_comm (B:ℤ) t] using bez,zpow_one]

theorem gap_phase {A B : ℕ} (hc : A.Coprime B) (ha : 0<A) (hb : 0<B) (hg : 3^A<2^B) :
    let D:=2^B-3^A
    ∃x : (ZMod D)ˣ, (x.val)^A=2 ∧ (x.val)^B=3 := by
  let D:=2^B-3^A
  have hcop := gap_coprime ha hb hg
  let u : (ZMod D)ˣ := ZMod.unitOfCoprime 2 hcop.1.symm
  let v : (ZMod D)ˣ := ZMod.unitOfCoprime 3 hcop.2.symm
  have huv : u^B=v^A := by
    apply Units.ext
    change (2:ZMod D)^B=3^A
    have eq := (ZMod.natCast_eq_zero_iff D D).2 (dvd_refl D)
    dsimp only [D] at eq
    rw [Nat.cast_sub hg.le] at eq
    push_cast at eq
    exact sub_eq_zero.mp eq
  obtain ⟨x,h1,h2⟩ := common_phase hc huv
  exact ⟨x,congrArg Units.val h1,congrArg Units.val h2⟩

theorem positional_sum (J : ℕ→ℕ) (A : ℕ) : positionalNumerator J A =
    ∑ i∈Finset.range A, 3^(A-1-i)*2^J i := by
  induction A with
  | zero => simp [positionalNumerator]
  | succ A ih =>
    rw [positionalNumerator,ih,Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,one_mul]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [show A-i=A-1-i+1 by omega,pow_succ];ring

private theorem permuted_sum {A B : ℕ} (ha : 0<A) (hc : A.Coprime B)
    {R : Type*} [AddCommMonoid R] (f : ℕ→R) :
    (∑i∈Finset.range A, f (A-1-B*i%A)) = ∑i∈Finset.range A, f i := by
  let t (i : Fin A) : Fin A := ⟨A-1-(B*i.val)%A,by omega⟩
  have hinj : Function.Injective t := by
    intro i j h
    have hh := congrArg Fin.val h
    change A-1-B*i.val%A=A-1-B*j.val%A at hh
    have hi := Nat.mod_lt (B*i.val) ha
    have hj := Nat.mod_lt (B*j.val) ha
    have eq : B*i.val ≡ B*j.val [MOD A] := by change _%_ = _%_;omega
    have eq' := Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one eq
    apply Fin.ext
    change i.val%A=j.val%A at eq'
    rwa [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at eq'
  let e := Equiv.ofBijective t ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩
  have perm:=e.sum_comp (fun i : Fin A => f i.val)
  change (∑i : Fin A, f (A-1-B*i.val%A))=∑i : Fin A, f i.val at perm
  exact ((Fin.sum_univ_eq_sum_range (fun i => f (A-1-B*i%A)) A).symm.trans perm).trans (Fin.sum_univ_eq_sum_range f A)

/-- Half-position schedule with an optional upward shift on a set of
ranked residues of the balanced mechanical schedule. -/
def liftedPlan (A B : ℕ) (P : ℕ→Bool) (i : ℕ) :=
  B*i/A + if P (A-1-B*i%A) then 1 else 0

/-- Exact cofactor for every such defect pattern, not a count or random model.
At a common phase the unperturbed terms have contiguous exponents in cyclic
order. Each selected site adds one copy of its original power since x^A=2. -/
theorem lift_phase {R : Type*} [CommRing R] {A B : ℕ}
    (ha : 0<A) (hb : 0<B) (hc : A.Coprime B) (P : ℕ→Bool)
    (x : R) (hx : x^A=2) (hy : x^B=3) :
    (x-1)*(positionalNumerator (liftedPlan A B P) A : ℕ) =
      x^((A-1)*(B-1))*(1+(x-1)*∑ j∈Finset.range A, if P j then x^j else 0) := by
  let E:=(A-1)*(B-1)
  have ex (i : ℕ) (hi : i<A) : B*(A-1-i)+A*(B*i/A) = E+(A-1-(B*i)%A) := by
    have h1:=Nat.mod_add_div (B*i) A
    have h2:=Nat.mod_lt (B*i) ha
    have h3 : A-1-i+i=A-1 := by omega
    have h4 := congrArg (fun z => B*z) h3
    simp only [Nat.mul_add] at h4
    have h5 := congrArg (fun z => (A-1)*z) (show B-1+1=B by omega)
    simp only [Nat.mul_add,Nat.mul_one] at h5
    dsimp [E]
    rw [Nat.mul_comm B (A-1)] at h4
    omega
  rw [positional_sum,Nat.cast_sum]
  push_cast
  have hh : (∑ i∈Finset.range A, (3:R)^(A-1-i)*2^(liftedPlan A B P i)) =
      x^E*∑ j∈Finset.range A,(x^j+if P j then x^j else 0) := by
    rw [←permuted_sum ha hc (fun z => x^z+if P z then x^z else 0),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hterm : (3:R)^(A-1-i)*2^(B*i/A)=x^E*x^(A-1-B*i%A) := by
      rw [←hy,←hx,←pow_mul,←pow_mul,←pow_add,←pow_add,ex i (Finset.mem_range.mp hi)]
    unfold liftedPlan
    cases b : P (A-1-B*i%A)
    · simpa using hterm
    · simp only [ite_true]
      linear_combination 2*hterm
  rw [hh,Finset.sum_add_distrib]
  have geo := geom_sum_mul x A
  rw [hx] at geo
  change _=x^E*_ 
  linear_combination x^E*geo

theorem mechanical_phase {R : Type*} [CommRing R] {A B : ℕ}
    (ha : 0<A) (hb : 0<B) (hc : A.Coprime B) (x : R) (hx : x^A=2) (hy : x^B=3) :
    (x-1)*(positionalNumerator (fun i => B*i/A) A : ℕ) = x^((A-1)*(B-1)) := by
  have hw : liftedPlan A B (fun _ => false)=(fun i => B*i/A) := by funext i;simp [liftedPlan]
  simpa [hw] using lift_phase ha hb hc (fun _ => false) x hx hy

def residueBand (u : ℕ) (j : ℕ) : Bool := decide (u≤j ∧ j<2*u)

theorem band_phase {R : Type*} [CommRing R] {A B u : ℕ} (ha : 0<A) (hb : 0<B)
    (hc : A.Coprime B) (hu : 2*u≤A)
    (x : R) (hx : x^A=2) (hy : x^B=3) :
    (x-1)*(positionalNumerator (liftedPlan A B (residueBand u)) A : ℕ) =
      x^((A-1)*(B-1))*(1-x^u+(x^u)^2) := by
  have e:=lift_phase ha hb hc (residueBand u) x hx hy
  have sets : (Finset.range A).filter (fun j => u≤j ∧ j<2*u)=Finset.Ico u (2*u) := by
    ext j;simp;omega
  have sm : (∑ j∈Finset.range A, if residueBand u j then x^j else 0)=∑ j∈Finset.Ico u (2*u),x^j := by
    simp only [residueBand,decide_eq_true_eq];rw [←Finset.sum_filter,sets]
  rw [e,sm]
  have eg:=geom_sum_Ico_mul x (show u≤2*u by omega)
  rw [show x^(2*u)=(x^u)^2 by rw [Nat.mul_comm,pow_mul]] at eg
  congr 1;linear_combination eg

/-- An interval of perturbed ranks [u,2u) gives a cyclotomic cofactor.
If such a numerator is actually divisible by the gap, the common phase
has x^(3u) = -1 modulo that same gap. -/
theorem band_forces_torsion {A B u : ℕ} (ha : 0<A) (hb : 0<B) (hc : A.Coprime B)
    (hu : 2*u≤A) (hg : 3^A<2^B)
    (hd : 2^B-3^A ∣ positionalNumerator (liftedPlan A B (residueBand u)) A) :
    let D:=2^B-3^A
    ∃x : (ZMod D)ˣ, x.val^A=2 ∧ x.val^B=3 ∧ x.val^(3*u)= -1 := by
  let D:=2^B-3^A
  obtain ⟨x,hx,hy⟩ := gap_phase hc ha hb hg
  have he := band_phase ha hb hc hu x.val hx hy
  have ez := (ZMod.natCast_eq_zero_iff _ D).2 hd
  rw [ez,mul_zero] at he
  have endeq : 1-x.val^u+(x.val^u)^2=0 := by
    apply (x.isUnit.pow _).mul_left_cancel
    rw [mul_zero];exact he.symm
  refine ⟨x,hx,hy,?_⟩
  rw [Nat.mul_comm,pow_mul]
  linear_combination (x.val^u+1)*endeq
theorem band_gap_divides {A B u : ℕ} (ha : 0<A) (hb : 0<B) (hc : A.Coprime B)
    (hu : 2*u≤A) (hg : 3^A<2^B)
    (hd : 2^B-3^A ∣ positionalNumerator (liftedPlan A B (residueBand u)) A) :
    (2^B-3^A) ∣ Nat.gcd (2^(6*u)-1) (3^(6*u)-1) := by
  let D:=2^B-3^A
  obtain ⟨x,hx,hy,he⟩ := band_forces_torsion ha hb hc hu hg hd
  have ex : x.val^(6*u)=1 := by
    rw [show 6*u=(3*u)*2 by ring,pow_mul,he];ring
  have all (j : ℕ) : (x.val^j)^(6*u)=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,ex,one_pow]
  have divides (v j : ℕ) (hv : 0<v) (hvj : x.val^j=(v:ZMod D)) : D∣v^(6*u)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ D).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hv),Nat.cast_pow,Nat.cast_one,←hvj,all,sub_self]
  exact Nat.dvd_gcd (divides 2 A (by decide) hx) (divides 3 B (by decide) hy)

/-- For a single raised rank at position 1, the only possible gap factors
divide gcd(2^6−1,3^6−1)=7; neither 1 nor 7 can be a coprime-count gap here. -/
theorem one_rank_nonintegral {A B : ℕ} (ha : 2≤A) (hb : 0<B) (hc : A.Coprime B)
    (hg : 3^A<2^B) :
    ¬(2^B-3^A)∣positionalNumerator (liftedPlan A B (residueBand 1)) A := by
  intro h
  have d7 : (2^B-3^A)∣7 := band_gap_divides (by omega) hb hc ha hg h
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp d7 with h1|hs
  · have := gap_one_counts (show 0<A by omega) (show 2^B=3^A+1 by omega)
    omega
  have eq : 2^B=3^A+7 := by omega
  have hB3 : 3≤B := by
    by_contra! h
    have hl := Nat.pow_le_pow_right (by decide : 0<2) (show B≤2 by omega)
    have hl3 := Nat.pow_le_pow_right (by decide : 0<3) ha
    omega
  have hbe : 2∣B := by
    by_contra hnot
    have H := congrArg (fun z : ℕ => (z:ZMod 3)) eq
    push_cast at H
    rw [show B=2*(B/2)+1 by omega,pow_succ,pow_mul,show (2:ZMod 3)^2=1 by decide,
        one_pow,one_mul,show (3:ZMod 3)=0 by decide,zero_pow (by omega : A≠0),zero_add] at H
    exact (by decide : (2:ZMod 3)≠7) H
  have hae : 2∣A := by
    by_contra hnot
    have H := congrArg (fun z : ℕ => (z:ZMod 8)) eq
    push_cast at H
    have hz : (2:ZMod 8)^B =0 := by
      rw [show B=B-3+3 by omega,pow_add,show (2:ZMod 8)^3=0 by decide,mul_zero]
    rw [hz,show A=2*(A/2)+1 by omega,pow_succ,pow_mul,show (3:ZMod 8)^2=1 by decide,one_pow,one_mul] at H
    exact (by decide : (0:ZMod 8)≠3+7) H
  have h2 := Nat.dvd_gcd hae hbe
  rw [hc.gcd_eq_one] at h2
  omega

/-- A mechanical schedule shifted by at most one at arbitrary sites is
nondecreasing whenever B≥A. -/
theorem liftedPlan_mono {A B : ℕ} (ha : 0<A) (hle : A≤B) (P : ℕ→Bool) (i : ℕ) :
    liftedPlan A B P i≤liftedPlan A B P (i+1) := by
  have hh : B*i/A+1≤B*(i+1)/A := by
    apply (Nat.le_div_iff_mul_le ha).mpr
    have h:=Nat.div_mul_le_self (B*i) A
    rw [Nat.add_mul,one_mul,Nat.mul_add,Nat.mul_one]
    omega
  unfold liftedPlan;split <;> split <;> omega

/-- Unrestricted length, unconditional family exclusion. All odd and half
counts are the true counts of the alleged trajectory, not proxy data. -/
theorem no_one_rank_cycle {n k A B : ℕ} (hn : 0<n) (hk : 0<k) (ha : 2<A)
    (hle : A≤B) (hc : A.Coprime B) (ret : Collatz.iterate k n=n)
    (hw : trace k n=scheduleWord (liftedPlan A B (residueBand 1)) A) : False := by
  let J := liftedPlan A B (residueBand 1)
  have hj0 : J 0=0 := by simp [J,liftedPlan,residueBand,show ¬A-1<2 by omega]
  have he : J A=B := by simp [J,liftedPlan,residueBand,show ¬A-1<2 by omega,
    Nat.mul_div_cancel _ (by omega : 0<A)]
  obtain ⟨ho,hb,hoff⟩ := schedule_data J hj0 (liftedPlan_mono (by omega) hle _) A
  have gap:=pow_gap hn hk ret
  have eq:=cycle_eq ret
  change trace k n=scheduleWord J A at hw
  rw [hw,ho,hb,he] at gap eq
  rw [hoff] at eq
  exact one_rank_nonintegral (by omega) (by omega) hc gap ⟨n,by rw [←eq,Nat.mul_comm]⟩

end CollatzLib.CycleShape
