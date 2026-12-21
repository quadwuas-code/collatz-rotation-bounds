import CollatzLib.SlopeRays

namespace CollatzLib.CycleShape
open Collatz

/-- All of these cutoffs depend only on the reduced odd count A, not on the
period multiplier or the height of the orbit. No termination assumption. -/
def rayMultiplierCut (A : ℕ) := 2*A*(3^A)^2
def rayPeriodCut (A : ℕ) := 3*(A*rayMultiplierCut A)
def rayMinimumCut (A : ℕ) := A*3^A+5

private theorem iter_comm (i j n : ℕ) : iterate i (iterate j n)=iterate j (iterate i n) := by
  rw [←iter_add,Nat.add_comm,iter_add]

private theorem cyclic_shift {n k i : ℕ} (hi : i≤k) (hc : iterate k n=n) :
    let m:=iterate i n
    iterate k m=m ∧ oddSteps (trace k m)=oddSteps (trace k n) ∧
    halves (trace k m)=halves (trace k n) ∧
    (∀s, iterate s m=m → iterate s n=n) := by
  let m:=iterate i n
  have back : iterate (k-i) m=n := by dsimp [m];rw [←iter_add,Nat.add_sub_of_le hi,hc]
  have h1 : trace k n=trace i n++trace (k-i) m := by rw [←trace_add,Nat.add_sub_of_le hi]
  have h2 : trace k m=trace (k-i) m++trace i n := by
    have h:=trace_add (k-i) i m
    rwa [Nat.sub_add_cancel hi,back] at h
  refine ⟨by rw [iter_comm,hc],?_,?_,?_⟩
  · rw [h2,h1,odd_append,odd_append,Nat.add_comm]
  · rw [h2,h1,halves_append,halves_append,Nat.add_comm]
  · intro s hs
    have h:=congrArg (iterate (k-i)) hs
    change iterate (k-i) (iterate s m)=iterate (k-i) m at h
    simpa only [iter_comm (k-i) s,back] using h

def RayWitness (A B n k g : ℕ) : Prop :=
  0<n ∧ 0<k ∧ ¬Standard n ∧ iterate k n=n ∧
  (∀i : Fin k, 0<i.val → iterate i.val n≠n) ∧
  oddSteps (trace k n)=A*g ∧ halves (trace k n)=B*g

instance (A B n k g : ℕ) : Decidable (RayWitness A B n k g) := by
  unfold RayWitness Standard
  infer_instance

/-- Even if the original member n is huge, its cycle contains a witness in
an explicit finite search box whose three sides depend only on A. -/
theorem bounded_ray_witness {A B n k g : ℕ} (w : RayWitness A B n k g) :
    ∃ m, m≤rayMinimumCut A ∧ k≤rayPeriodCut A ∧ g≤rayMultiplierCut A ∧
      RayWitness A B m k g := by
  obtain ⟨hn,hk,hs,hc,hf0,ha,hb⟩ := w
  have hf : ∀s, 0<s → s<k → iterate s n≠n := fun s h1 h2 => hf0 ⟨s,h2⟩ h1
  have hnon : (Finset.range k).Nonempty := ⟨0,Finset.mem_range.mpr hk⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (Finset.range k) (fun i => iterate i n) hnon
  have hi' := Finset.mem_range.mp hi
  let m:=iterate i n
  have hlo (j : ℕ) (hj : j<k) : m≤iterate j n := hmin j (Finset.mem_range.mpr hj)
  have hm32 : 32≤m := minimum_of_verified_basin hn hk hc hs basin32 i hi'
  let C:=m/3-1
  have hfloor (j : ℕ) (hj : j<k) : 3*(C+1)≤iterate j n := by
    have hh:=hlo j hj;dsimp [C];omega
  have hz := cycle_has_odd hn hk hc
  rw [ha] at hz
  have hg : 0<g := Nat.pos_of_mul_pos_left hz
  let V:=3^A
  let D:=2^B-V
  have hD : 0<D := by
    apply Nat.sub_pos_of_lt
    have h := pow_gap hn hk hc
    rw [ha,hb,pow_mul,pow_mul] at h
    by_contra! hh
    exact (not_lt_of_ge (Nat.pow_le_pow_left hh g)) h
  have hV : 0<V := Nat.pow_pos (by decide)
  have qa := ray_with_floor hn hk hc hf hfloor ha hb
  change 9*C*((9*g-1)*D^2+2*D*V)≤2*A*V^2 at qa
  have hl : 9*C*D≤A*V := by
    apply (Nat.mul_le_mul_right_iff (Nat.mul_pos (by decide : 0<2) hV)).mp
    nlinarith only [qa,Nat.zero_le (9*C*((9*g-1)*D^2))]
  have ml : m≤rayMinimumCut A := by
    have hs1 := Nat.le_mul_of_pos_right (9*C) hD
    have hs2 : m≤3*C+5 := by dsimp [C];omega
    change m≤A*V+5
    omega
  have q9 := (first_return_ray hn hk hc hs hf ha hb).2
  change 81*((9*g-1)*D^2+2*D*V)≤2*A*V^2 at q9
  have gcut : g≤rayMultiplierCut A := by
    have hs1 := Nat.le_mul_of_pos_right (9*g-1) (Nat.pow_pos (n:=2) hD)
    change g≤2*A*V^2
    omega
  have kcut : k≤rayPeriodCut A := by
    have hl := fixed_count_length hn hc
    rw [ha] at hl
    exact hl.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ gcut))
  obtain ⟨mc,ma,mb,mlift⟩ := cyclic_shift hi'.le hc
  change iterate k m=m at mc
  refine ⟨m,ml,kcut,gcut,iter_pos i hn,hk,fun hm => hs (standard_if_hit hc hi'.le hm),mc,?_,ma.trans ha,mb.trans hb⟩
  exact fun j hj he => hf0 j hj (mlift _ he)

/-- A finite decision, not a search up to a guessed trajectory size. -/
def rayTest (A B : ℕ) : Bool := decide (∃ n : Fin (rayMinimumCut A+1),
  ∃ k : Fin (rayPeriodCut A+1), ∃ g : Fin (rayMultiplierCut A+1), RayWitness A B n k g)

theorem rayTest_exact (A B : ℕ) : rayTest A B=true ↔ ∃n k g, RayWitness A B n k g := by
  unfold rayTest
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨n,k,g,h⟩;exact ⟨n,k,g,h⟩
  · rintro ⟨n,k,g,h⟩
    obtain ⟨m,hm,hk,hg,hw⟩ := bounded_ray_witness h
    exact ⟨⟨m,by omega⟩,⟨k,by omega⟩,⟨g,by omega⟩,hw⟩

/-- Denominator of the slope (#halves)/(#odd steps), in lowest terms. -/
def reducedOdd (w : List Bool) := oddSteps w / (oddSteps w).gcd (halves w)

/-- A single *finite* question for each reduced odd count, including arbitrarily
large common count multipliers. The exhaustive box is not claimed practical. -/
def denominatorTest (A : ℕ) : Bool := decide (∃ n : Fin (rayMinimumCut A+1),
  ∃ k : Fin (rayPeriodCut A+1), 0<n.val ∧ 0<k.val ∧ ¬Standard n.val ∧
  iterate k.val n.val=n.val ∧ reducedOdd (trace k.val n.val)=A)

/-- Exact equivalence. There is no uniform bound on A here, and no extrapolation
from finitely many tests. The genuinely open part is making the row verdict
false simultaneously for every A. -/
theorem noOtherCycle_iff_denominatorTests :
    NoOtherCycle ↔ ∀ A : ℕ, 17≤A → denominatorTest A=false := by
  constructor
  · intro h A _
    cases he : denominatorTest A with
    | false => rfl
    | true =>
      unfold denominatorTest at he
      obtain ⟨n,k,hn,hk,hs,hc,_⟩ := of_decide_eq_true he
      exact False.elim (hs (h n k hn hk hc))
  · intro rows n k0 hn hk0 hc0
    change Standard n
    by_contra hs
    obtain ⟨k,hk,hc,hf⟩ := exists_first_return hk0 hc0
    let a:=oddSteps (trace k n)
    let b:=halves (trace k n)
    let g:=a.gcd b
    let A:=a/g
    let B:=b/g
    have ha : oddSteps (trace k n)=A*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
    have hb : halves (trace k n)=B*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
    have hl := ray_odd_lower hn hk hc hs ha hb
    have wr : RayWitness A B n k g := ⟨hn,hk,hs,hc,fun j hj => hf j hj j.isLt,ha,hb⟩
    obtain ⟨m,hm,hK,_,w⟩ := bounded_ray_witness wr
    obtain ⟨hmp,_,hms,hmc,_,hma,hmb⟩ := w
    have hrow : denominatorTest A=true := by
      unfold denominatorTest;apply decide_eq_true
      refine ⟨⟨m,by omega⟩,⟨k,by omega⟩,hmp,hk,hms,hmc,?_⟩
      change reducedOdd (trace k m)=A
      unfold reducedOdd
      rw [hma,hmb,←ha,←hb]
    rw [rows A hl] at hrow
    contradiction

end CollatzLib.CycleShape
