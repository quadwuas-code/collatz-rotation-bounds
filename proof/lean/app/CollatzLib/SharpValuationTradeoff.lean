import CollatzLib.ClosedOddPrice
namespace CollatzLib.CycleShape.ValuationDistance
open Collatz RankRate RankCost

private theorem bits_of_cap {x t:Nat}(h:x+1≤2^t):bits x≤t:=by
  have c:(x:ℝ)+1≤2^t:=by exact_mod_cast h
  have l:=Real.log_le_log (by positivity:0<(x:ℝ)+1) c
  rw [Real.log_pow] at l;exact (div_le_iff₀ (Real.log_pos (by norm_num:(1:ℝ)<2))).mpr l

/-- Two-sided log-height cost plus cyclic endpoint charging. For a
half-turn the two points swap after k steps; that gives a separate,
stronger inequality with just half the mismatch count. -/
theorem two_sided_odd_rate {A:Nat}(w:RowReturn A)(odd:w.n%2=1)(minimum:∀j,w.n ≤ iterate j w.n)
    {k:Nat}(kp:0<k)(ka:k<A*w.g):
    let a:=A*w.g;let x:=w.n;let y:=hopIter k x;let s:=oddHamming a x y;let V:=mass a x y
    let C:=157*((a.log2:ℝ)+1)+633+(V:ℝ)/2
    (alpha-1)*(a:ℝ) ≤ (alpha^s-1)*C ∧ (k+k=a → (alpha-1)*(k:ℝ) ≤ (alpha^(s/2)-1)*C):=by
  let a:=A*w.g;let b:=w.B*w.g;let x:=w.n;let y:=hopIter k x;let r:=a-k
  let s:=oddHamming a x y;let V:=mass a x y;let H:=157*(a.log2+1)+631;let I:=(V+2)/2
  let C:=157*((a.log2:ℝ)+1)+633+(V:ℝ)/2
  have oa:oddSteps (trace w.k w.n)=a:=w.odd
  obtain ⟨ap,rx,_,first⟩:=first_raw_hops odd w.hk w.ret w.first
  rw [oa] at ap rx first
  have clk:ClockFacts a b x:=(full_facts w odd minimum).1
  have mincap:=short_partner rx clk.time clk.near kp ka
  change min y (hopIter r x)≤2^I*x at mincap
  obtain ⟨j,jp,ja,cap,dist,half⟩:∃j,0<j ∧ j<a ∧ hopIter j x≤2^I*x ∧
      oddHamming a x (hopIter j x)=s ∧ (k+k=a→j=k):=by
    by_cases v:y≤hopIter r x
    · rw [min_eq_left v] at mincap;exact ⟨k,kp,ka,mincap,rfl,fun _=>rfl⟩
    · rw [min_eq_right (by omega)] at mincap
      exact ⟨r,by dsimp [r];omega,by dsimp [r];omega,mincap,complement_distance rx ka.le,fun h=>by dsimp [r];omega⟩
  let z:=hopIter j x
  have zo:z%2=1:=(hop_bridge j x odd).2.2.1
  have rz:hopIter a z=z:=by dsimp only [z];rw [←(hop_chain ..).1,Nat.add_comm j a,(hop_chain ..).1,rx]
  have ps:ShortPeriodic x:=⟨b,ap.trans clk.below,clk.closed⟩
  have zs:ShortPeriodic z:=by
    refine ⟨b,ap.trans clk.below,?_⟩
    have t:shortIter (hopTime j x) x=z:=(hop_bridge j x odd).1
    rw [←t,←(short_add ..).1,Nat.add_comm _ b,(short_add ..).1,clk.closed]
  have no (i:Nat):hopIter i x≠hopIter i z:=fun eq=>first j jp ja (hop_inj_periodic ps zs odd zo eq).symm
  have cx:x+1≤2^H:=clk.bits
  have cz:z+1≤2^(H+I):=by
    have c:=Nat.mul_le_mul_left (2^I) cx;rw [pow_add]
    have one:0<(2:Nat)^I:=by positivity
    nlinarith only [c,cap,one]
  have xbit:=bits_of_cap (cx.trans (Nat.pow_le_pow_right (by decide) (show H≤H+I by omega)))
  have zbit:=bits_of_cap cz
  have hlim:((H+I:Nat):ℝ)+1≤C:=by
    have u:2*I≤V+2:=by dsimp [I];omega
    have v:(2:ℝ)*I≤V+2:=by exact_mod_cast u
    dsimp only [C,H];push_cast;linarith only [v]
  have applyrate (p n:Nat)(rate:(alpha-1)*(n:ℝ)+(((H+I:Nat):ℝ)+1)≤alpha^p*(((H+I:Nat):ℝ)+1)):
      (alpha-1)*(n:ℝ)≤(alpha^p-1)*C:=by
    have u:=mul_le_mul_of_nonneg_left hlim (sub_nonneg.mpr (one_le_pow₀ (by linarith [alpha_laws.1]:1≤alpha) (n:=p)))
    nlinarith only [rate,u]
  change (alpha-1)*(a:ℝ)≤(alpha^s-1)*C ∧ _
  refine ⟨applyrate s a ?_,?_⟩
  · have q:=closed_odd_price ap odd zo rx rz no xbit zbit
    change (alpha-1)*(a:ℝ)+(((H+I:Nat):ℝ)+1)≤alpha^(oddHamming a x z)*(((H+I:Nat):ℝ)+1) at q
    rwa [dist] at q
  · intro eq
    have je:=half eq
    have xz:hopIter k x=z:=by rw [←je]
    have zx:hopIter k z=x:=by rw [←xz,←(hop_chain ..).1,eq,rx]
    have sh:=ham_append k k x z;rw [eq,xz,zx,dist,ham_symm k z x] at sh
    have hh:oddHamming k x z=s/2:=by omega
    apply applyrate (s/2) k
    have q:=swapped_odd_price kp odd zo xz zx no xbit zbit
    change (alpha-1)*(k:ℝ)+(((H+I:Nat):ℝ)+1)≤alpha^(oddHamming k x z)*(((H+I:Nat):ℝ)+1) at q
    rwa [hh] at q
end CollatzLib.CycleShape.ValuationDistance
