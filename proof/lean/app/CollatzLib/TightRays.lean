import CollatzLib.FiniteModulusBarrier
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CollatzLib.CycleShape

private theorem log_ratio_irr : Irrational (Real.log 3 / Real.log 2) := by
  rintro ⟨q,hq⟩
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have l3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have pos : (0:ℝ)<(q:ℝ) := by rw [hq];exact div_pos l3 l2
  have qp : 0<q := by exact_mod_cast pos
  have npos := Rat.num_pos.mpr qp
  let a:=q.num.toNat
  have na : (a:ℤ)=q.num := Int.toNat_of_nonneg npos.le
  have nar : (a:ℝ)=(q.num:ℝ) := by exact_mod_cast na
  have ap : 0<a := by dsimp [a];omega
  have dp : (0:ℝ)<q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def,←nar] at hq
  have e := (div_eq_div_iff dp.ne' l2.ne').mp hq
  have ln : Real.log ((3:ℝ)^q.den)=Real.log ((2:ℝ)^a) := by rw [Real.log_pow,Real.log_pow];linarith only [e]
  have hv := Real.log_injOn_pos (x₁:=(3:ℝ)^q.den) (x₂:=(2:ℝ)^a) (show 0<(3:ℝ)^q.den by positivity) (show 0<(2:ℝ)^a by positivity) ln
  have eq : 3^q.den=2^a := by exact_mod_cast hv
  have hd : 2 ∣ 2^a := dvd_pow_self 2 ap.ne'
  rw [←eq] at hd
  exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow hd)

private theorem frac_hits {α lo hi : ℝ} (hr : Irrational α)
    (hl : 0≤lo) (hu : hi≤1) (hlh : lo<hi) :
    ∃ s : ℕ, lo<Int.fract (s*α) ∧ Int.fract (s*α)<hi := by
  let : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
  let W : Set (AddCircle (1:ℝ)) := (fun x:ℝ => (x:AddCircle (1:ℝ))) '' Set.Ioo lo hi
  have hop : IsOpen W := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hne : W.Nonempty := (Set.nonempty_Ioo.mpr hlh).image _
  have hd : DenseRange (fun n : ℕ => n • (α : AddCircle (1:ℝ))) :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using hr))
  obtain ⟨s,x,hx,he⟩ := hd.exists_mem_open hop hne
  have hx' : x∈Set.Ico 0 ((0:ℝ)+1) := ⟨hl.trans hx.1.le,by linarith [hx.2]⟩
  have hs' : Int.fract (s*α)∈Set.Ico 0 ((0:ℝ)+1) := ⟨Int.fract_nonneg _,by simpa using Int.fract_lt_one (s*α)⟩
  have hy : (x : AddCircle (1:ℝ)) = ((Int.fract ((s:ℝ)*α):ℝ):AddCircle (1:ℝ)) := by
    rw [AddCircle.coe_fract,←nsmul_eq_mul,AddCircle.coe_nsmul];exact he
  have e := (AddCircle.coe_eq_coe_iff_of_mem_Ico hx' hs').mp hy
  exact ⟨s,e ▸ hx⟩

/-- The progression used to defeat a fixed modulus attains *arbitrarily
small relative positive gaps*. This uses density of irrational rotation,
not a numerical assumption about continued fractions. -/
theorem tight_stride {T E : ℕ} (ht : 0<T) (he : 0<E) :
  ∃ s t : ℕ, 0<s ∧ 3^(T*s)<2^(T*t+1) ∧ E*2^(T*t+1)<(E+1)*3^(T*s) := by
  let α:=Real.log 3/Real.log 2
  let h:ℝ:=1/(T:ℝ)
  let ξ:=Real.log (((E:ℝ)+1)/E) / Real.log 2
  have tpos : (0:ℝ)<T := by exact_mod_cast ht
  have epos : (0:ℝ)<E := by exact_mod_cast he
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have l3 := Real.log_pos (by norm_num : (1:ℝ)<3)
  have ratio : (1:ℝ)<((E:ℝ)+1)/E := (lt_div_iff₀ epos).mpr (by linarith)
  have ξp : 0<ξ := div_pos (Real.log_pos ratio) l2
  have hp : 0<h := one_div_pos.mpr tpos
  have hle : h≤1 := by
    dsimp [h];apply (div_le_iff₀ tpos).mpr
    have : (1:ℝ)≤T := by exact_mod_cast ht
    linarith
  let d:=min (h/2) (ξ/(2*T))
  have dp : 0<d := lt_min (by positivity) (by positivity)
  have d1 : d≤h/2 := min_le_left _ _
  have d2 : d≤ξ/(2*T) := min_le_right _ _
  obtain ⟨s,hs₁,hs₂⟩ := frac_hits (α:=α) log_ratio_irr (show 0≤h-d by linarith) hle (by linarith : h-d<h)
  have sp : 0<s := by
    by_contra! hs
    have hh : s=0 := by omega
    rw [hh,Nat.cast_zero,zero_mul,Int.fract_zero] at hs₁
    linarith
  let t:ℕ:=⌊s*α⌋₊
  have αp : 0<α := div_pos l3 l2
  have floor_eq : (t:ℝ)+Int.fract (s*α)=s*α := by
    have hfloor := Int.natCast_floor_eq_floor (show 0≤s*α by positivity)
    have eh : (t:ℝ)=(⌊s*α⌋:ℤ) := by exact_mod_cast hfloor
    rw [eh];exact Int.floor_add_fract _
  have inv : (T:ℝ)*h=1 := by dsimp [h];field_simp
  have hhi : (T:ℝ)*d≤ξ/2 := by
    have hx: d*(2*T)≤ξ := (le_div_iff₀ (by positivity)).mp d2
    nlinarith
  let z:ℝ:= (T:ℝ)*t+1-(T:ℝ)*s*α
  have zpos : 0<z := by
    have hsub:=mul_lt_mul_of_pos_left hs₂ tpos
    dsimp [z];nlinarith only [hsub,inv,congrArg (fun y:ℝ=>(T:ℝ)*y) floor_eq]
  have zsmall : z<ξ := by
    have hsub:=mul_lt_mul_of_pos_left hs₁ tpos
    dsimp [z];nlinarith only [hsub,inv,hhi,ξp,congrArg (fun y:ℝ=>(T:ℝ)*y) floor_eq]
  have αeq : α*Real.log 2=Real.log 3 := div_mul_cancel₀ _ l2.ne'
  have ldiff : Real.log ((2:ℝ)^(T*t+1))-Real.log ((3:ℝ)^(T*s))=z*Real.log 2 := by
    rw [Real.log_pow,Real.log_pow];push_cast;dsimp [z]
    linear_combination ((T:ℝ)*s)*αeq
  have zp:=mul_pos zpos l2
  have gap : (3:ℝ)^(T*s)<2^(T*t+1) := (Real.log_lt_log_iff (by positivity) (by positivity)).mp (by linarith)
  have zz:=mul_lt_mul_of_pos_right zsmall l2
  have endeq : ξ*Real.log 2 = Real.log (((E:ℝ)+1)/E) := div_mul_cancel₀ _ l2.ne'
  rw [endeq] at zz
  have hi : (E:ℝ)*2^(T*t+1)<((E:ℝ)+1)*3^(T*s) := by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_div (by positivity) (by positivity)] at zz
    linarith
  exact ⟨s,t,sp,by exact_mod_cast gap,by exact_mod_cast hi⟩

private theorem gap_factors {u v : ℕ} (hle : v≤u) (r : ℕ) :
    (u-v)∣(u^r-v^r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨z,hz⟩ := ih
    have hp : v^r≤u^r := Nat.pow_le_pow_left hle _
    obtain ⟨c,hc⟩ : ∃c,u=v+c := ⟨u-v,by omega⟩
    have eq : u^r = v^r+(u-v)*z := by omega
    have e : u^(r+1) = v^(r+1)+(u-v)*(v^r+z*u) := by
      rw [pow_succ,pow_succ,eq]
      rw [hc]
      rw [Nat.add_sub_cancel_left]
      ring
    exact ⟨v^r+z*u,by omega⟩

private theorem gap_root {u v N : ℕ} (hv : 0<v) (hle : v<u) (s : ℕ)
    (h : N*(u^(s+1)-v^(s+1))<v^(s+1)) : N*(u-v)<v := by
  have h1 : v^s≤u^s := Nat.pow_le_pow_left hle.le _
  have h2 := Nat.mul_le_mul_right u h1
  have h3 := Nat.mul_le_mul_left (v^s) hle.le
  have h4 : v^s*(u-v) ≤ u^(s+1)-v^(s+1) := by
    rw [pow_succ,pow_succ,Nat.mul_sub];omega
  have h5 := lt_of_le_of_lt (Nat.mul_le_mul_left N h4) h
  rw [pow_succ,show N*(v^s*(u-v)) = v^s*(N*(u-v)) by ring] at h5
  exact (Nat.mul_lt_mul_left (Nat.pow_pos hv)).mp h5

/-- Dividing both counts by their gcd improves the relative gap, and the
reduced gap divides the original gap. Thus reduction cannot introduce a
factor from a modulus the original gap already avoided. -/
theorem reduce_tight_counts {a b M N : ℕ} (ha : 0<a) (hg : 3^a<2^b)
    (hc : Nat.Coprime (2^b-3^a) M) (ht : N*(2^b-3^a)<3^a) :
    ∃ A B : ℕ, A.Coprime B ∧ 3^A<2^B ∧ (2^B-3^A).Coprime M ∧ N*(2^B-3^A)<3^A := by
  let d:=a.gcd b
  let A:=a/d
  let B:=b/d
  have hp : 0<d := Nat.gcd_pos_of_pos_left _ ha
  have ea : A*d=a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have eb : B*d=b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have er : A.Coprime B := Nat.coprime_div_gcd_div_gcd hp
  have pa : (3^A)^d=3^a := by rw [←pow_mul,ea]
  have pb : (2^B)^d=2^b := by rw [←pow_mul,eb]
  have hu : 3^A<2^B := by
    by_contra! hh
    have h := Nat.pow_le_pow_left hh d
    rw [pa,pb] at h;omega
  have hd := gap_factors hu.le d
  rw [pa,pb] at hd
  refine ⟨A,B,er,hu,hc.of_dvd_left hd,?_⟩
  have e : d-1+1=d := by omega
  apply gap_root (by positivity) hu (d-1)
  rwa [e,pa,pb]

/-- Simultaneously: arbitrarily high reduced odd count, arbitrarily fine
positive power gap, and no prime factor from any preassigned modulus. -/
theorem primitive_tight_blind_counts (M R E : ℕ) (hm : 0<M) :
    ∃A B : ℕ, R<A ∧ A.Coprime B ∧ 3^A<2^B ∧ (2^B-3^A).Coprime M ∧ E*(2^B-3^A)<3^A := by
  let K:=E+3^R+1
  obtain ⟨T,ht,blind⟩:=blind_stride M hm
  obtain ⟨s,t,hs,hg,close⟩:=tight_stride ht (show 0<K from Nat.zero_lt_succ _)
  let a:=T*s
  let b:=T*t+1
  change 3^a<2^b at hg
  have kop : K*(2^b-3^a)<3^a := by
    change K*2^b<(K+1)*3^a at close
    rw [Nat.mul_sub]
    have z:=Nat.mul_le_mul_left K hg.le
    rw [Nat.add_mul K 1 (3^a),one_mul] at close
    exact Nat.sub_lt_left_of_lt_add (Nat.mul_le_mul_left K hg.le) (by simpa only [Nat.add_comm (K*3^a)] using close)
  obtain ⟨A,B,co,gg,cc,tt⟩:=reduce_tight_counts (Nat.mul_pos ht hs) hg (blind s t hs hg) kop
  have Dp : 0<2^B-3^A:=Nat.sub_pos_of_lt gg
  have high : R<A := by
    by_contra! small
    have ub:=Nat.pow_le_pow_right (by decide : 0<3) small
    have lb:=Nat.le_mul_of_pos_right K Dp
    have hk : 3^R≤K := (Nat.le_add_left (3^R) E).trans (Nat.le_succ _)
    exact (not_lt_of_ge ub) (lt_of_le_of_lt (le_trans hk lb) tt)
  have kle : E≤K := (Nat.le_add_right E _).trans (Nat.le_succ _)
  exact ⟨A,B,high,co,gg,cc,lt_of_le_of_lt (Nat.mul_le_mul_right _ kle) tt⟩
end CollatzLib.CycleShape
