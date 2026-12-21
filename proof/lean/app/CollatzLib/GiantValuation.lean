import CollatzLib.SharpValuationTradeoff
namespace CollatzLib.CycleShape.ValuationDistance
open Collatz RankRate

private theorem bracket:19/12<alpha ∧ alpha<65/41:=by
  have l:=Real.log_pos (by norm_num:(1:ℝ)<2)
  have lo:=Real.log_lt_log (by positivity:0<(2:ℝ)^19) (by norm_num:(2:ℝ)^19<3^12)
  have hi:=Real.log_lt_log (by positivity:0<(3:ℝ)^41) (by norm_num:(3:ℝ)^41<2^65)
  rw [Real.log_pow,Real.log_pow] at lo hi;push_cast at lo hi
  exact ⟨(lt_div_iff₀ l).mpr (by linarith),(div_lt_iff₀ l).mpr (by linarith)⟩

private theorem log_small {a:Nat}(large:2^36≤a):157*((a.log2:ℝ)+1)+633<(a:ℝ)/100000:=by
  have ap:0<a:=(by decide:0<2^36).trans_le large
  have jl:36≤a.log2:=(Nat.le_log2 ap.ne').mpr large
  have all (j:Nat)(jlarge:36≤j):100000*(157*(j+1)+633)<2^j:=by
    induction j,jlarge using Nat.le_induction with
    | base=>decide
    | succ i hi ih=>rw [Nat.pow_succ];have z:=Nat.mul_lt_mul_of_pos_right ih (by decide:0<2);nlinarith only [z,Nat.zero_le i]
  have u:(100000:ℝ)*(157*((a.log2:ℝ)+1)+633)<(a:ℝ):=by exact_mod_cast (all a.log2 jl).trans_le (Nat.log2_self_le ap.ne')
  linarith

/-- Generic numeric extraction: ord=1 for a full period and ord=2 for
a transposed half period. All numerical calculations are exact rationals. -/
private theorem numeric {a n ord s d V E p J U W:Nat}(large:2^36≤a)(time:n*ord=a)
    (pr:d≤p)(marked:s/2≤J)(v:V≤(s/2)*E)(wp:0<W)
    (price:(alpha-1)*(n:ℝ)≤(alpha^d-1)*(157*((a.log2:ℝ)+1)+633+(V:ℝ)/2))
    (test:(ord:ℝ)*(((65:ℝ)/41)^p-1)*(1/100000+(J:ℝ)*U/(2*W))<7/12):
    U*a < W*E:=by
  have lo:=bracket.1;have hi:=bracket.2
  have pow:alpha^d≤((65:ℝ)/41)^p:= (pow_le_pow_left₀ (by linarith) hi.le _).trans (pow_le_pow_right₀ (by norm_num) pr)
  have pj:0≤((65:ℝ)/41)^p-1:=sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have vr:(V:ℝ)≤(J:ℝ)*E:=by exact_mod_cast v.trans (Nat.mul_le_mul_right _ marked)
  have num:(n:ℝ)*ord=a:=by exact_mod_cast time
  have big:0<(a:ℝ):=by exact_mod_cast (by decide:0<2^36).trans_le large
  have wn:(0:ℝ)<W:=by exact_mod_cast wp
  by_contra! small
  have fake:(W:ℝ)*E≤(U:ℝ)*a:=by exact_mod_cast small
  have be:(E:ℝ)≤((U:ℝ)*a)/W:=(le_div_iff₀ wn).mpr (by linarith only [fake])
  have val:=mul_le_mul_of_nonneg_left be (Nat.cast_nonneg (α:=ℝ) J)
  have r:157*((a.log2:ℝ)+1)+633+(V:ℝ)/2≤(a:ℝ)*(1/100000+(J:ℝ)*U/(2*W)):=by
    calc
      _≤(a:ℝ)/100000+((J:ℝ)*(((U:ℝ)*a)/W))/2:=by linarith only [log_small large,vr,val]
      _=_:=by ring
  have c:(7:ℝ)/12*(n:ℝ)≤(alpha-1)*n:=
    mul_le_mul_of_nonneg_right (by linarith only [lo]) (Nat.cast_nonneg ..)
  have u:=mul_le_mul_of_nonneg_right (sub_le_sub_right pow 1) (show (0:ℝ)≤157*((a.log2:ℝ)+1)+633+(V:ℝ)/2 by positivity)
  have rho:=mul_le_mul_of_nonneg_left r pj
  have sc:=mul_le_mul_of_nonneg_right (c.trans (price.trans (u.trans rho))) (Nat.cast_nonneg (α:=ℝ) ord)
  have bad:=mul_lt_mul_of_pos_right test big
  nlinarith only [sc,bad,congrArg (fun t:ℝ=>(7/12)*t) num]

/-- At ≥2^36 odd updates, at most four mismatches at any rotation
force a jump exceeding 10.9% of the entire odd period (19.2% at
a half turn); ≤5 and ≤6 force jumps exceeding 6.4% and 2.6%. -/
theorem large_jump_table {A:Nat}(w:RowReturn A)(odd:w.n%2=1)(minimum:∀j,w.n ≤ iterate j w.n)
    {k E:Nat}(kp:0<k)(ka:k<A*w.g)(large:2^36≤A*w.g)
    (jump:∀i,i<A*w.g→Nat.dist (hopExp (hopIter i w.n)) (hopExp (hopIter i (hopIter k w.n)))≤E):
    let a:=A*w.g;let s:=oddHamming a w.n (hopIter k w.n)
    (s≤4→109*a<1000*E) ∧ (s≤5→64*a<1000*E) ∧ (s≤6→26*a<1000*E) ∧
     (k+k=a→s≤4→192*a<1000*E):=by
  let a:=A*w.g;let y:=hopIter k w.n;let s:=oddHamming a w.n y;let V:=mass a w.n y
  have oa:oddSteps (trace w.k w.n)=a:=w.odd
  have ret:=(first_raw_hops odd w.hk w.ret w.first).2.1;rw [oa] at ret
  have v:V≤(s/2)*E:=balanced_cap ret k jump
  have cost:=two_sided_odd_rate w odd minimum kp ka
  have co:=cost.1;have haf:=cost.2
  change (s≤4→109*a<1000*E) ∧ (s≤5→64*a<1000*E) ∧ (s≤6→26*a<1000*E) ∧ (k+k=a→s≤4→192*a<1000*E)
  refine ⟨fun h=>?_,fun h=>?_,fun h=>?_,fun half h=>?_⟩
  · exact numeric (s:=s) (d:=s) (ord:=1) (p:=4) (J:=2) large (Nat.mul_one _) h (by omega) v (by decide) co (by norm_num)
  · exact numeric (s:=s) (d:=s) (ord:=1) (p:=5) (J:=2) large (Nat.mul_one _) h (by omega) v (by decide) co (by norm_num)
  · exact numeric (s:=s) (d:=s) (ord:=1) (p:=6) (J:=3) large (Nat.mul_one _) h (by omega) v (by decide) co (by norm_num)
  · exact numeric (s:=s) (d:=s/2) (ord:=2) (p:=2) (J:=2) large (by omega:k*2=a) (by omega) (by omega) v (by decide) (haf half) (by norm_num)
end CollatzLib.CycleShape.ValuationDistance
