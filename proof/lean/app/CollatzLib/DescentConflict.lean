import CollatzLib.ActualRoof
import CollatzLib.HighRoofWindow
namespace CollatzLib.CycleShape.OddRoof
open Collatz ValuationDistance RankCost

theorem high_from_factor_shortfall {b x t:Nat}(bp:0<b)(ret:shortIter b x=x)
    (first:∀h,0<h→h<b→shortIter h x≠x)(short:(actualFactors b t x).card<b):
    ∃j,j<b ∧ 2^t ≤ shortIter j x:=by
  by_contra! all
  have one:Set.InjOn (fun j=>windowWord t (shortIter j x)) ((Finset.range b):Set Nat):=by
    intro i il j jl eq;have it:=Finset.mem_range.mp il;have jt:=Finset.mem_range.mp jl
    have h:shortIter i x%2^t=shortIter j x%2^t:=(windowWord_eq_iff ..).mp eq
    rw [Nat.mod_eq_of_lt (all i it),Nat.mod_eq_of_lt (all j jt)] at h
    exact phase_inj ret first it jt h
  have cover: (actualFactors b t x).card=b:=by
    dsimp only [actualFactors];rw [Finset.card_image_of_injOn one,Finset.card_range]
  omega

/-- A true positive cycle exceeding the indicated geometry creates a
concrete long high window contradicting the *statement* of finite descent
at these constants. The library does not assume the external theorem or
claim to have formalized it. n is the exact floor log₂ of the witness. -/
theorem witness_against_constants {A:Nat}(w:RowReturn A)(odd:w.n%2=1)(minimum:∀j,w.n ≤ iterate j w.n)
    {k S K u:Nat}(kp:0<k)(ka:k<A*w.g)(up:0<u)
    (few:oddHamming (A*w.g) w.n (hopIter k w.n)≤S)
    (sectionWidth:(w.B*w.g)/((A*w.g)/(A*w.g).gcd k)+1≤u)
    (room:2*S*((K+1)*u+1)+(w.B*w.g)/((A*w.g)/(A*w.g).gcd k)+1 < w.B*w.g):
    let b:=w.B*w.g;let x:=w.n
    ∃i,let y:=shortIter i x;let n:=y.log2
      2^u≤y ∧ (∀j,j≤K*n→y≤(shortIter j y)^2) ∧
      (actualFactors b n x).card≤(2*S+1)*n:=by
  let a:=A*w.g;let b:=w.B*w.g;let x:=w.n;let s:=oddHamming a x (hopIter k x)
  let t:=(K+1)*u+1;let M:=a/(a.gcd k)
  have oa:oddSteps (trace w.k w.n)=a:=w.odd
  obtain ⟨ap,rx,_,_⟩:=first_raw_hops odd w.hk w.ret w.first
  rw [oa] at ap rx
  have clk:ClockFacts a b x:=(full_facts w odd minimum).1
  have units (n:Nat):(actualFactors b n x).card≤2*S*n+b/M+1:=
    (true_binary_capacity ap odd rx clk.time kp ka n).trans (by
      change 2*s*n+b/M+1≤2*S*n+b/M+1
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 few)) _) _)
  have span:(actualFactors b t x).card<b:=(units t).trans_lt room
  obtain ⟨j,_,high⟩:=high_from_factor_shortfall (ap.trans clk.below) clk.closed clk.first span
  let X:=fun z=>shortIter z x
  have min_ (j:Nat):X 0≤X j:=by change x ≤ shortIter j x;rw [←raw_short_exact];exact minimum _
  have grow (j:Nat):X (j+1)≤2*X j:=by
    change shortIter (j+1) x≤2*shortIter j x
    rw [(short_add j 1 x).1];change shortStep (shortIter j x)≤_
    dsimp only [shortStep];split_ifs <;> omega
  obtain ⟨i,xy,hinfo⟩:=high_window X min_ grow up high
  have yp:0<X i:=(Nat.two_pow_pos _).trans_le xy
  have ng:u≤(X i).log2:=(Nat.le_log2 yp.ne').mpr xy
  refine ⟨i,xy,?_,?_⟩
  · intro j jl;rw [←(short_add ..).1];exact hinfo j jl
  · have cp:=units (X i).log2
    change b/M+1≤u at sectionWidth
    change (actualFactors b (X i).log2 x).card≤(2*S+1)*(X i).log2
    rw [Nat.add_mul,Nat.one_mul];omega
end CollatzLib.CycleShape.OddRoof
