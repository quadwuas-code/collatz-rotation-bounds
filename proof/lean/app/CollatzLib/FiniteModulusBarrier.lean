import CollatzLib.RotationDenominator
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Log

namespace CollatzLib.CycleShape
open Collatz

private theorem exponent_class {p g T : ℕ} (h : g.Coprime p) (ht : p.totient ∣ T) (q : ℕ) :
    g^(T*q) ≡ 1 [MOD p] := by
  obtain ⟨c,hc⟩ := ht
  have e := ((Nat.ModEq.pow_totient h).pow c).pow q
  simpa [hc, pow_mul] using e

/-- Every finite modulus has a single arithmetic progression of count pairs
whose positive power gap is relatively prime to that modulus. The 2- and
3-parts cause no problem since neither prime divides a positive gap. -/
theorem blind_stride (M : ℕ) (hM : 0<M) :
    ∃ T : ℕ, 0<T ∧ ∀ s t : ℕ, 0<s → 3^(T*s)<2^(T*t+1) →
        Nat.Coprime (2^(T*t+1)-3^(T*s)) M := by
  let T := M.factorial
  have hT : 0<T := Nat.factorial_pos _
  refine ⟨T,hT,?_⟩
  intro s t hs hg
  let D := 2^(T*t+1)-3^(T*s)
  change D.Coprime M
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
  have hd : p∣D := dvd_trans hpd (Nat.gcd_dvd_left _ _)
  have hm : p∣M := dvd_trans hpd (Nat.gcd_dvd_right _ _)
  have h23 := gap_coprime (Nat.mul_pos hT hs) (Nat.zero_lt_succ _) hg
  have pne2 : p≠2 := by
    intro he; subst p
    exact (Nat.prime_two.coprime_iff_not_dvd.mp h23.1.symm) hd
  have pne3 : p≠3 := by
    intro he; subst p
    exact (Nat.prime_three.coprime_iff_not_dvd.mp h23.2.symm) hd
  have ph := hp.two_le
  have plarge : 3<p := by omega
  have ht : p.totient ∣ T := by
    rw [Nat.totient_prime hp]
    exact Nat.dvd_factorial (by omega) (le_trans (Nat.sub_le p 1) (Nat.le_of_dvd hM hm))
  have htwo : Nat.Coprime 2 p := Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr
      (fun hdiv => (not_le_of_gt plarge) (le_trans (Nat.le_of_dvd (by decide : 0<2) hdiv) (by decide))))
  have hthree : Nat.Coprime 3 p := Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr
      (fun hdiv => (not_le_of_gt plarge) (Nat.le_of_dvd (by decide : 0<3) hdiv)))
  have he3 := exponent_class hthree ht s
  have he2 : 2^(T*t+1) ≡ 2 [MOD p] := by
    simpa [pow_succ] using (exponent_class htwo ht t).mul_right 2
  have hd0 : D ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hd
  have he1 : 2^(T*t+1) ≡ 1 [MOD p] := by
    have := hd0.add he3
    dsimp only [D] at this
    simpa only [Nat.sub_add_cancel hg.le,zero_add] using this
  have he := he2.symm.trans he1
  change 2%p=1%p at he
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
  omega

theorem near_blind_counts {T : ℕ} (hT : 0<T) (a : ℕ) :
    ∃ t, let b:=T*t+1; 3^a < 2^b ∧ 2^b ≤ 2^(T+1)*3^a := by
  let u := Nat.log2 (3^a)
  use u/T+1
  let b := T*(u/T+1)+1
  change 3^a<2^b ∧ 2^b≤2^(T+1)*3^a
  have eq := Nat.mod_add_div u T
  have rem := Nat.mod_lt u hT
  have he : b = T*(u/T)+T+1 := by dsimp [b];ring
  have il : u<b := by omega
  have ih : b≤(T+1)+u := by omega
  constructor
  · exact (Nat.log2_lt (by positivity)).mp il
  · calc
      _ ≤ 2^((T+1)+u) := Nat.pow_le_pow_right (by decide) ih
      _ = 2^(T+1)*2^u := pow_add _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.log2_self_le (by positivity))

/-- Cumulative half counts just before the successive odd steps. The alternate
choice moves one half across the third odd step. -/
def posPlan (alt : Bool) (i : ℕ) := if alt && decide (i=2) then 2 else (3^i).log2

def positionalNumerator (J : ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | a+1 => 3*positionalNumerator J a + 2^J a

theorem posPlan_bounds (e : Bool) (i : ℕ) :
    2^(posPlan e i) ≤ 3^i ∧ 3^i ≤ 4*2^(posPlan e i) := by
  unfold posPlan; split
  · rename_i hh
    have hi : i=2 := by simpa using (Bool.and_eq_true_iff.mp hh).2
    subst i;decide
  · have h1 := Nat.log2_self_le (show 3^i≠0 by positivity)
    have h2 := Nat.lt_log2_self (n := 3^i)
    rw [pow_succ] at h2
    exact ⟨h1,by omega⟩

theorem posPlan_rises (e : Bool) (i : ℕ) : posPlan e i < posPlan e (i+1) := by
  by_cases hi : i=1 ∨ i=2
  · rcases hi with rfl|rfl <;> cases e <;> decide
  · have hi2 : i≠2 := by omega
    have hj2 : i+1≠2 := by omega
    simp [posPlan,hi2,hj2]
    apply (Nat.le_log2 (by positivity)).mpr
    have h := Nat.log2_self_le (show 3^i≠0 by positivity)
    rw [pow_succ,pow_succ]
    omega

theorem plan_volume (e : Bool) (a : ℕ) :
    a*3^a ≤ 12*positionalNumerator (posPlan e) a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := (posPlan_bounds e a).2
    simp only [positionalNumerator,pow_succ]
    nlinarith only [ih,h]

theorem plan_perturbation (z : ℕ) :
    positionalNumerator (posPlan false) (z+3) =
      positionalNumerator (posPlan true) (z+3) + 4*3^z := by
  induction z with
  | zero => decide
  | succ z ih =>
    rw [Nat.succ_add]
    change 3*positionalNumerator (posPlan false) (z+3)+2^posPlan false (z+3) =
      3*positionalNumerator (posPlan true) (z+3)+2^posPlan true (z+3)+4*3^(z+1)
    have hs : posPlan false (z+3) = posPlan true (z+3) := by
      have h : z+3≠2 := by omega
      simp [posPlan,h]
    rw [ih,hs,pow_succ]
    ring

/-- Choose one of the two prefix patterns whose rational point is definitely
not an integer: a nontrivial gap coprime to 6 cannot divide their difference. -/
theorem exists_nonintegral_plan {a b : ℕ} (ha : 3≤a) (hg : 3^a<2^b) :
    ∃ e : Bool, ¬ (2^b-3^a) ∣ positionalNumerator (posPlan e) a := by
  have hb : 0<b := by
    by_contra! hh;have hz : b=0 := by omega
    rw [hz,pow_zero] at hg;exact (not_lt_of_ge (Nat.one_le_pow _ _ (by decide))) hg
  let D:=2^b-3^a
  have hc := gap_coprime (show 0<a by omega) hb hg
  have hn : D≠1 := by
    intro he
    have hh : 2^b=3^a+1 := by dsimp [D] at he;omega
    have := gap_one_counts (show 0<a by omega) hh;omega
  have he := plan_perturbation (a-3)
  rw [show a-3+3=a by omega] at he
  by_contra! h
  have hd : D ∣ 4*3^(a-3) := (Nat.dvd_add_iff_right (h true)).mpr (he ▸ h false)
  have h2 : Nat.Coprime D 4 := hc.1.pow_right 2
  exact hn ((h2.mul_right (hc.2.pow_right _)).eq_one_of_dvd hd)

theorem schedule_positive {a b : ℕ} (hg : 3^a<2^b) (e : Bool) {i : ℕ} (hi : i<a) :
    posPlan e i < b := by
  have h := (posPlan_bounds e i).1
  have hpow := Nat.pow_le_pow_right (by decide : 0<3) hi.le
  by_contra! h'
  have := Nat.pow_le_pow_right (by decide : 0<2) h'
  omega
/-- One standard (uncompressed) odd step followed by a prescribed number of halves. -/
def oddRun (d : ℕ) := true :: List.replicate d false

theorem zeros (d : ℕ) : oddSteps (List.replicate d false)=0 ∧ halves (List.replicate d false)=d ∧ offset (List.replicate d false)=0 := by
  induction d with
  | zero => decide
  | succ d ih => simp only [List.replicate_succ,oddSteps,halves,offset_even,ih.1,ih.2.1,ih.2.2,mul_zero];simp

def scheduleWord (J : ℕ→ℕ) : ℕ→List Bool
  | 0 => []
  | i+1 => scheduleWord J i ++ oddRun (J (i+1)- J i)

theorem schedule_data (J : ℕ→ℕ) (h0 : J 0=0) (hstep : ∀i, J i≤J (i+1)) (a : ℕ) :
    oddSteps (scheduleWord J a)=a ∧ halves (scheduleWord J a)=J a ∧
    offset (scheduleWord J a)=positionalNumerator J a := by
  induction a with
  | zero => simp [scheduleWord,oddSteps,halves,h0,positionalNumerator]
  | succ a ih =>
    have hz := zeros (J (a+1)-J a)
    simp only [scheduleWord,oddRun, odd_append,halves_append,offset_append,offset_odd,oddSteps,halves,
               ih.1,ih.2.1,ih.2.2,hz.1,hz.2.1,hz.2.2,positionalNumerator]
    have hs := hstep a
    constructor
    · trivial
    · constructor
      · omega
      · ring

def endPlan (e : Bool) (a b i : ℕ) := if i<a then posPlan e i else b

theorem endPlan_step {a b : ℕ} (hg : 3^a<2^b) (e : Bool) (i : ℕ) :
    endPlan e a b i ≤ endPlan e a b (i+1) := by
  unfold endPlan
  split <;> split
  · exact (posPlan_rises _ _).le
  · exact (schedule_positive hg _ (by assumption)).le
  · omega
  · exact le_rfl

theorem endPlan_numerator (e : Bool) (a b i : ℕ) (hi : i≤a) :
    positionalNumerator (endPlan e a b) i=positionalNumerator (posPlan e) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [positionalNumerator,positionalNumerator]
    rw [ih (by omega)];simp [endPlan,show i<a by omega]

theorem schedule_is_prefix (J : ℕ→ℕ) {i a : ℕ} (h : i≤a) :
    ∃ t, scheduleWord J a = scheduleWord J i ++ t := by
  induction a, h using Nat.le_induction with
  | base => exact ⟨[],by simp⟩
  | succ a h ih =>
    obtain ⟨t,ht⟩ := ih
    use t++oddRun (J (a+1)-J a)
    rw [scheduleWord,ht,List.append_assoc]

/-- For each finite modulus, a genuine positional cycle word whose exact
positive rational fixed point is arbitrarily large, is NOT an integer, and
has denominator coprime to that modulus. Its every designated odd boundary
is at least the designated starting point. -/
theorem unbounded_blind_words (M R : ℕ) (hm : 0<M) :
    ∃ (a b : ℕ) (J : ℕ→ℕ), R<a ∧ J 0=0 ∧ J a=b ∧ (∀ i<a, J i<J (i+1)) ∧
      3^a<2^b ∧
      let w := scheduleWord J a
      let d := 2^b-3^a
      oddSteps w=a ∧ halves w=b ∧ d.Coprime M ∧ ¬d ∣ offset w ∧ R*d<offset w ∧
      ∀ i<a, ∃ t, w=scheduleWord J i++t ∧ offset w≤offset (t++scheduleWord J i) := by
  obtain ⟨T,hT,hstride⟩ := blind_stride M hm
  let K:=2^(T+1)
  let s:=12*(R+1)*K+4
  let a:=T*s
  have hK : 0<K := Nat.two_pow_pos _
  have hs : 0<s := by dsimp [s];omega
  have hsle : s≤a := Nat.le_mul_of_pos_left _ hT
  have siz : 12*(R+1)*K<a := by dsimp only [s] at hsle;omega
  have hcl : R<a ∧ 3≤a := by
    have hsm := Nat.le_mul_of_pos_right (12*(R+1)) hK
    omega
  obtain ⟨t,hg,hu⟩ := near_blind_counts hT a
  let b:=T*t+1
  change 3^a<2^b at hg
  change 2^b≤K*3^a at hu
  obtain ⟨e,hbad⟩ := exists_nonintegral_plan hcl.2 hg
  let J:=endPlan e a b
  have hj0 : J 0=0 := by dsimp [J,endPlan];rw [if_pos (by omega)];cases e <;> decide
  have hja : J a=b := by simp [J,endPlan]
  have hjstep := endPlan_step hg e
  have hstrict (i : ℕ) (hi : i<a) : J i < J (i+1) := by
    dsimp [J,endPlan];rw [if_pos hi];split
    · exact posPlan_rises _ _
    · exact schedule_positive hg e hi
  obtain ⟨hoa,hba,hc⟩ := schedule_data J hj0 hjstep a
  have hn := endPlan_numerator e a b a (le_rfl)
  change positionalNumerator J a=_ at hn
  rw [hn] at hc
  refine ⟨a,b,J,hcl.1,hj0,hja,hstrict,hg,hoa,hba.trans hja,hstride s t hs hg,?_,?_,?_⟩
  · rwa [hc]
  · rw [hc]
    have vl := plan_volume e a
    have hr : R*(2^b-3^a) ≤ R*(K*3^a) := Nat.mul_le_mul_left R (le_trans (Nat.sub_le _ _) hu)
    have hh : 12*(R*K)<a := by nlinarith only [siz,hK]
    have hmul := Nat.mul_lt_mul_of_pos_right hh (Nat.pow_pos (a := 3) (n := a) (by decide))
    nlinarith only [hr,hmul,vl]
  · intro i hi
    obtain ⟨t,htt⟩ := schedule_is_prefix J hi.le
    refine ⟨t,htt,?_⟩
    have hd := schedule_data J hj0 hjstep i
    have hj : J i=posPlan e i := if_pos hi
    have hpref : 2^halves (scheduleWord J i)≤3^oddSteps (scheduleWord J i) := by
      rw [hd.1,hd.2.1,hj];exact (posPlan_bounds e i).1
    have hwgap : 3^oddSteps (scheduleWord J i++t) ≤ 2^halves (scheduleWord J i++t) := by
      rw [←htt,hoa,hba,hja];exact hg.le
    have eq := rotation_congruence (scheduleWord J i) t hwgap
    apply (Nat.mul_le_mul_left_iff (Nat.two_pow_pos (halves (scheduleWord J i)))).mp
    rw [htt]
    exact le_trans (Nat.mul_le_mul_right _ hpref) (by omega)
end CollatzLib.CycleShape
