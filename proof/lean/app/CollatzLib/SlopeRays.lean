import CollatzLib.Packing
import CollatzLib.SmallCertificate

namespace CollatzLib.CycleShape
open Collatz

theorem ray_root {a b g m : ℕ} (hg : 0<g) (hgap : 3^(a*g)<2^(b*g))
    (hmin : 2^(b*g)*m^(a*g)≤(3*m+1)^(a*g)) :
    3^a<2^b ∧ 2^b*m^a≤(3*m+1)^a := by
  simp only [pow_mul] at hgap hmin
  rw [←mul_pow] at hmin
  constructor
  · by_contra! hl
    exact (not_lt_of_ge (Nat.pow_le_pow_left hl _)) hgap
  · by_contra! hl
    exact (not_lt_of_ge hmin) (Nat.pow_lt_pow_left hl hg.ne')

/-- The minimum test excludes the *whole ray* of exponent pairs with
reduced odd count at most 16, not just returning words of bounded length. -/
theorem ray_odd_lower {n k a b g : ℕ} (hn : 0<n) (hk : 0<k) (hc : iterate k n=n)
    (hs : ¬ Standard n) (ha : oddSteps (trace k n)=a*g) (hb : halves (trace k n)=b*g) :
    17≤a := by
  have hp := cycle_has_odd hn hk hc
  rw [ha] at hp
  have hmin := minimum_bound hn hc (minimum_of_verified_basin hn hk hc hs basin32)
  have hgap := pow_gap hn hk hc
  rw [ha,hb] at hmin hgap
  have hg : 0<g := Nat.pos_of_mul_pos_left hp
  have hz : 0<a := Nat.pos_of_mul_pos_right hp
  obtain ⟨hl,hu⟩ := ray_root hg hgap hmin
  by_contra! small
  have cert : ∀ i : Fin 17, i.val = 0 ∨
      97^i.val < 2^(Nat.log2 (3^i.val)+1)*32^i.val := by decide
  have hx := (cert ⟨a,small⟩).resolve_left hz.ne'
  have e : Nat.log2 (3^a)<b := (Nat.log2_lt (by positivity)).mpr hl
  have hy := Nat.mul_le_mul_right (32^a) (Nat.pow_le_pow_right (n:=2) (by decide) e)
  change 2^b*32^a≤97^a at hu
  change 97^a < 2^(Nat.log2 (3^a)+1)*32^a at hx
  exact (not_lt_of_ge hu) (lt_of_lt_of_le hx hy)

private theorem quadratic_bernoulli (v d j : ℕ) :
    (2*v^2+2*(j+1)*d*v+(j+1)*j*d^2)*v^(j+1) ≤ 2*(v+d)^(j+1)*v^2 := by
  induction j with
  | zero => simp;ring_nf;exact le_rfl
  | succ j ih =>
    let F (i : ℕ) := 2*v^2+2*(i+1)*d*v+(i+1)*i*d^2
    have he : F (j+1)*v ≤ F j*(v+d) := by
      dsimp [F]
      nlinarith only [Nat.zero_le ((j+1)*j*d^3)]
    calc
      _ = (F (j+1)*v)*v^(j+1) := by dsimp [F];rw [Nat.pow_succ v (j+1)];ring
      _ ≤ (F j*(v+d))*v^(j+1) := Nat.mul_le_mul_right _ he
      _ = (F j*v^(j+1))*(v+d) := by ring
      _ ≤ (2*(v+d)^(j+1)*v^2)*(v+d) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ (v+d) (j+1)];ring

/-- Along any fixed exponent ray (a,b), the sparse ninth-power bound puts an
explicit finite ceiling on the multiplier g for the first return. -/
theorem ray_multiplicity_bound {a g u v C : ℕ} (hg : 0<g) (hv : 0<v) (hlt : v<u)
    (hp : C*u^(9*g)≤(a*g+C)*v^(9*g)) :
    (9*C)*((9*g-1)*(u-v)^2+2*(u-v)*v) ≤ 2*a*v^2 := by
  let d:=u-v
  have hu : v+d=u := by dsimp [d];omega
  have hj : 9*g-1+1=9*g := by omega
  have hq := quadratic_bernoulli v d (9*g-1)
  rw [hj,hu] at hq
  have h1 := Nat.mul_le_mul_left C hq
  have h2 := Nat.mul_le_mul_right (2*v^2) hp
  have he : C*(2*u^(9*g)*v^2)=C*u^(9*g)*(2*v^2) := by ring
  rw [he] at h1
  have l := h1.trans h2
  have hl : (C*(2*v^2+2*(9*g)*d*v+(9*g)*(9*g-1)*d^2))*v^(9*g) ≤
      ((a*g+C)*(2*v^2))*v^(9*g) := by
    convert l using 1 <;> ring
  have bound := (Nat.mul_le_mul_right_iff (Nat.pow_pos (n:=9*g) hv)).mp hl
  apply (Nat.mul_le_mul_right_iff hg).mp
  change ((9*C)*((9*g-1)*d^2+2*d*v))*g ≤ 2*a*v^2*g
  nlinarith only [bound]

/-- The minimum may be retained in the coupled exponent-multiplier bound. -/
theorem ray_with_floor {n k a b g C : ℕ} (hn : 0<n) (hk : 0<k) (hc : iterate k n=n)
    (hf : ∀s, 0<s → s<k → iterate s n≠n) (hmin : ∀i<k, 3*(C+1)≤iterate i n)
    (ha : oddSteps (trace k n)=a*g) (hb : halves (trace k n)=b*g) :
    (9*C)*((9*g-1)*(2^b-3^a)^2+2*(2^b-3^a)*3^a)≤2*a*(3^a)^2 := by
  have hp := first_return_ninth_bound hn hk hc hf hmin
  have gap := pow_gap hn hk hc
  have hz := cycle_has_odd hn hk hc
  rw [ha,hb] at hp gap; rw [ha] at hz
  have hr : 3^a<2^b := by
    by_contra! hh
    have := Nat.pow_le_pow_left hh g
    rw [←pow_mul,←pow_mul] at this;omega
  apply ray_multiplicity_bound (Nat.pos_of_mul_pos_left hz) (by positivity) hr
  simpa only [pow_mul,Nat.mul_comm 9 g] using hp

theorem first_return_ray {n k a b g : ℕ} (hn : 0<n) (hk : 0<k) (hc : iterate k n=n)
    (hs : ¬ Standard n) (hf : ∀s, 0<s → s<k → iterate s n≠n)
    (ha : oddSteps (trace k n)=a*g) (hb : halves (trace k n)=b*g) :
    17≤a ∧ 81*((9*g-1)*(2^b-3^a)^2+2*(2^b-3^a)*3^a)≤2*a*(3^a)^2 := by
  have lo := minimum_of_verified_basin hn hk hc hs basin32
  exact ⟨ray_odd_lower hn hk hc hs ha hb,ray_with_floor hn hk hc hf (C:=9) (fun i hi => le_trans (by decide) (lo i hi)) ha hb⟩
end CollatzLib.CycleShape
