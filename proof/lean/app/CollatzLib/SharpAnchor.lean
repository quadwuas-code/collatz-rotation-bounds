import CollatzLib.MechanicalSpacing
import CollatzLib.FiniteRays
import CollatzLib.Ladder
namespace CollatzLib.CycleShape
open Collatz

def slopeDrift (A B k n : ℕ) : ℤ :=
    (A:ℤ)*halves (trace k n) - (B:ℤ)*oddSteps (trace k n)

theorem drift_add (A B i j n : ℕ) :
    slopeDrift A B (i+j) n=slopeDrift A B i n+slopeDrift A B j (iterate i n) := by
  unfold slopeDrift;rw [trace_add,halves_append,odd_append];push_cast;ring

theorem rotated_counts_at {k n : ℕ} (ret : iterate k n=n) (s : ℕ) :
    oddSteps (trace k (iterate s n))=oddSteps (trace k n) ∧ halves (trace k (iterate s n))=halves (trace k n) := by
  have eq : trace (k+s) n=trace (s+k) n := by rw [Nat.add_comm k s]
  rw [trace_add k s,ret,trace_add s k] at eq
  have o:=congrArg oddSteps eq;have b:=congrArg halves eq
  rw [odd_append,odd_append] at o;rw [halves_append,halves_append] at b;omega

/-- A phase at maximum drift has no prefix with halving density above
the entire cycle's density. Existence is unconditional for any cycle. -/
theorem anchor_prefix {A B k n g : ℕ} (hk : 0<k) (ret : iterate k n=n)
    (oa : oddSteps (trace k n)=A*g) (he : halves (trace k n)=B*g) :
    ∃s<k, ∀j≤k, A*halves (trace j (iterate s n))≤B*oddSteps (trace j (iterate s n)) := by
  let F (i : ℕ):=slopeDrift A B i n
  have zero : F k=0 := by dsimp [F,slopeDrift];rw [oa,he];push_cast;ring
  have shift (i : ℕ) : F (k+i)=F i := by dsimp only [F];rw [drift_add,ret,show slopeDrift A B k n=0 from zero,zero_add]
  obtain ⟨s,hs,maxi⟩:=Finset.exists_max_image (Finset.range k) F ⟨0,Finset.mem_range.mpr hk⟩
  have sk:=Finset.mem_range.mp hs
  refine ⟨s,sk,?_⟩
  intro j hj
  have top : F (s+j)≤F s := by
    by_cases early : s+j<k
    · exact maxi _ (Finset.mem_range.mpr early)
    · rw [←show k+(s+j-k)=s+j by omega,shift]
      exact maxi _ (Finset.mem_range.mpr (by omega))
  have h:=drift_add A B s j n
  change F (s+j)=F s+slopeDrift A B j (iterate s n) at h
  have d : slopeDrift A B j (iterate s n)≤0 := by omega
  unfold slopeDrift at d
  exact_mod_cast sub_nonpos.mp d

theorem prefix_offset_upper {A B k x : ℕ} (ap : 0<A)
    (pre : ∀j≤k,A*halves (trace j x)≤B*oddSteps (trace j x)) :
    offset (trace k x)≤positionalNumerator (mechJ A B 0) (oddSteps (trace k x)) := by
  induction k with
  | zero => simp [trace,oddSteps,positionalNumerator]
  | succ k ih =>
    have old:=ih (fun j hj=>pre j (by omega))
    let t:=trace k x
    let y:=iterate k x
    have bound : halves t≤mechJ A B 0 (oddSteps t) := by
      dsimp [mechJ]
      exact (Nat.le_div_iff_mul_le ap).mpr (by rw [Nat.mul_comm];exact pre k (by omega))
    change offset t≤positionalNumerator (mechJ A B 0) (oddSteps t) at old
    have full : trace (k+1) x=t++trace 1 y:=trace_add k 1 x
    rw [full,odd_append,offset_append]
    by_cases even : y%2=0
    · have wo : trace 1 y=[false] := by simp [trace,even]
      simpa [wo,oddSteps] using old
    · have wo : trace 1 y=[true] := by simp [trace,even]
      simp only [wo,oddSteps,offset_odd,offset_nil,pow_zero,add_zero,pow_succ,one_mul,mul_one,positionalNumerator]
      have hb:=Nat.pow_le_pow_right (by decide : 0<2) bound
      nlinarith only [old,hb]

private theorem pn_append (J : ℕ→ℕ) (l m : ℕ) :
    positionalNumerator J (l+m)=3^m*positionalNumerator J l + positionalNumerator (fun i=>J (l+i)) m := by
  induction m with
  | zero => simp [positionalNumerator]
  | succ m ih =>
    rw [Nat.add_succ,positionalNumerator,ih,positionalNumerator,pow_succ];ring

private theorem pn_base_shift (J : ℕ→ℕ) (h k : ℕ) :
    positionalNumerator (fun i=>h+J i) k=2^h*positionalNumerator J k := by
  induction k with
  | zero => simp [positionalNumerator]
  | succ k ih => rw [positionalNumerator,positionalNumerator,ih,pow_add];ring

/-- Repeating a mechanical template scales its numerator by exactly the
same geometric factor as its full denominator. -/
theorem mechanical_repeat {A B : ℕ} (ap : 0<A) (gap : 3^A≤2^B) (g : ℕ) :
    ∃f, (0<g → 0<f) ∧
      positionalNumerator (mechJ A B 0) (A*g)=f*mechC A B 0 ∧
      (2^B)^g=(3^A)^g+(2^B-3^A)*f := by
  let U:=2^B
  let V:=3^A
  have eq : V+(U-V)=U := Nat.add_sub_of_le gap
  induction g with
  | zero => exact ⟨0,by omega,by simp [positionalNumerator],by simp⟩
  | succ g ih =>
    obtain ⟨f,_,num,den⟩:=ih
    change U^g=V^g+(U-V)*f at den
    let J:=mechJ A B 0
    have shift : (fun i=>J (A*g+i))=(fun i=>B*g+J i) := by
      funext i;dsimp [J,mechJ]
      rw [show B*(A*g+i)=B*i+A*(B*g) by ring,Nat.add_mul_div_left _ _ ap,Nat.add_comm]
    refine ⟨V*f+U^g,fun _=>Nat.add_pos_right _ (Nat.two_pow_pos _ |> fun h => Nat.pow_pos h),?_,?_⟩
    · rw [Nat.mul_succ,pn_append,shift,pn_base_shift,num,pow_mul]
      change V*(f*mechC A B 0)+U^g*mechC A B 0=(V*f+U^g)*mechC A B 0;ring
    · change U^(g+1)=V^(g+1)+(U-V)*(V*f+U^g)
      rw [pow_succ,pow_succ]
      calc
        _ = U^g*(V+(U-V)) := by rw [eq]
        _ = _ := by nlinarith only [congrArg (fun z=>z*V) den]

/-- A genuine anchored odd member is no larger than the mechanical
minimum, with exactly the REDUCED gap as denominator, irrespective of g. -/
theorem sharp_anchor {A B n k g : ℕ} (hn : 0<n) (hk : 0<k) (ret : iterate k n=n)
    (oa : oddSteps (trace k n)=A*g) (he : halves (trace k n)=B*g) :
    ∃s<k, let x:=iterate s n
      x%2=1 ∧ (∀j≤k,A*halves (trace j x)≤B*oddSteps (trace j x)) ∧
        (2^B-3^A)*x≤mechC A B 0 := by
  have oz:=cycle_has_odd hn hk ret;rw [oa] at oz
  have ap : 0<A := Nat.pos_of_mul_pos_right oz
  have gp : 0<g := Nat.pos_of_mul_pos_left oz
  have gap : 3^A<2^B := by
    have gh:=pow_gap hn hk ret;rw [oa,he,pow_mul,pow_mul] at gh
    by_contra! ge;exact (not_lt_of_ge (Nat.pow_le_pow_left ge g)) gh
  obtain ⟨s,hs,pre⟩:=anchor_prefix hk ret oa he
  let x:=iterate s n
  have xc : iterate k x=x := by dsimp [x];rw [←iter_add,Nat.add_comm,iter_add,ret]
  have ⟨a0,b0⟩:=rotated_counts_at ret s
  change oddSteps (trace k x)=_ at a0;change halves (trace k x)=_ at b0
  rw [oa] at a0;rw [he] at b0
  have odd : x%2=1 := by
    by_contra no
    have eve : x%2=0 := by omega
    have h:=pre 1 hk;change A*halves (trace 1 x)≤B*oddSteps (trace 1 x) at h
    simp [trace,eve,halves,oddSteps] at h;omega
  refine ⟨s,hs,odd,pre,?_⟩
  have u:=prefix_offset_upper ap pre
  change offset (trace k x)≤positionalNumerator (mechJ A B 0) (oddSteps (trace k x)) at u
  have exacts:=cycle_eq xc
  rw [a0,b0,pow_mul,pow_mul] at exacts;rw [a0] at u
  obtain ⟨f,fp,eq,den⟩:=mechanical_repeat ap gap.le g
  rw [eq,←exacts,den,Nat.add_sub_cancel_left] at u
  apply (Nat.mul_le_mul_right_iff (fp gp)).mp
  calc
    _ = x*((2^B-3^A)*f) := by ring
    _ ≤ f*mechC A B 0 := u
    _ = _ := Nat.mul_comm _ _
/-- The worst uniform height cap in a reduced row occurs at the very
first halving count with positive power gap. -/
def firstHalf (A : ℕ) := (3^A).log2+1
def rowGap (A : ℕ) := 2^firstHalf A-3^A
def anchorCut (A : ℕ) := mechC A (firstHalf A) 0 / rowGap A

theorem rowGap_pos (A : ℕ) : 0<rowGap A := by
  have e:=Nat.lt_log2_self (n:=3^A);change 0<2^((3^A).log2+1)-3^A;omega

theorem mech_increment {A : ℕ} (ha : 0<A) (b : ℕ) : mechC A (b+1) 0≤2*mechC A b 0 := by
  dsimp only [mechC];rw [positional_sum,positional_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have ii:=Finset.mem_range.mp hi
  have j : mechJ A (b+1) 0 i≤mechJ A b 0 i+1 := by
    simp only [mechJ,add_zero,add_mul,one_mul,Nat.add_div ha,Nat.div_eq_of_lt ii,add_zero]
    split <;> omega
  have p:=Nat.pow_le_pow_right (by decide : 0<2) j
  rw [pow_succ] at p
  nlinarith only [Nat.mul_le_mul_left (3^(A-1-i)) p]

private theorem double_gap (u v : ℕ) (le : v≤u) : 2*(u-v)≤u*2-v := by omega

theorem cap_at_first {A B x : ℕ} (ha : 0<A) (gap : 3^A<2^B)
    (bound : (2^B-3^A)*x≤mechC A B 0) : x≤anchorCut A := by
  let L:=firstHalf A
  have low : L≤B := (Nat.log2_lt (by positivity : 3^A≠0)).mpr gap
  have dp:=rowGap_pos A
  have go (j : ℕ) : (2^(L+j)-3^A)*x≤mechC A (L+j) 0 → (2^L-3^A)*x≤mechC A L 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro h;apply ih
      have pc : 3^A≤2^(L+j) := by
        have l : 3^A<2^L := Nat.lt_of_sub_pos dp
        exact l.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
      have mono : 2*(2^(L+j)-3^A)≤2^(L+j+1)-3^A := by
        rw [pow_succ 2 (L+j)];exact double_gap _ _ pc
      have c:=mech_increment ha (L+j)
      rw [←Nat.add_assoc] at h
      nlinarith only [h,c,Nat.mul_le_mul_right x mono]
  have res:=go (B-L) (by simpa only [Nat.add_sub_of_le low] using bound)
  apply (Nat.le_div_iff_mul_le dp).mpr
  change x*(2^L-3^A)≤mechC A L 0
  rwa [Nat.mul_comm]

theorem anchor_forever {A B x k : ℕ} (hk : 0<k) (ret : iterate k x=x) (zero : slopeDrift A B k x=0)
    (pre : ∀j≤k,A*halves (trace j x)≤B*oddSteps (trace j x)) :
    ∀j, A*halves (trace j x)≤B*oddSteps (trace j x) := by
  intro j
  have zerom (l : ℕ):slopeDrift A B (l*k) x=0 := by
    induction l with
    | zero => simp [slopeDrift,trace,halves,oddSteps]
    | succ l ih => rw [Nat.succ_mul,drift_add,ih,iterate_mul_period ret l,zero,add_zero]
  have eq : (j/k)*k+j%k=j := by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have dr:=drift_add A B ((j/k)*k) (j%k) x
  rw [eq,zerom,iterate_mul_period ret _,zero_add] at dr
  have h:=pre (j%k) (Nat.mod_lt j hk).le
  have hh : slopeDrift A B (j%k) x≤0 := by unfold slopeDrift;apply sub_nonpos.mpr;exact_mod_cast h
  rw [←dr] at hh;unfold slopeDrift at hh
  exact_mod_cast sub_nonpos.mp hh

/-- Unconditional slope ceiling for any hypothetical nonstandard return.
The comparison 97^5<2^8·32^5 is strict. -/
theorem slope_below_eight_fifths {A B n k g : ℕ} (hn : 0<n) (hk : 0<k) (ret : iterate k n=n)
    (ns : ¬Standard n) (oa : oddSteps (trace k n)=A*g) (he : halves (trace k n)=B*g) :
    5*B<8*A := by
  have nz:=cycle_has_odd hn hk ret;rw [oa] at nz
  have ap :=Nat.pos_of_mul_pos_right nz
  have gp :=Nat.pos_of_mul_pos_left nz
  have height:=minimum_bound hn ret (minimum_of_verified_basin hn hk ret ns basin32)
  rw [oa,he,pow_mul,pow_mul,pow_mul,←mul_pow] at height
  have bound:=(Nat.pow_le_pow_iff_left gp.ne').mp height
  change 2^B*32^A≤97^A at bound
  have p:=Nat.pow_le_pow_left bound 5
  have power (u t : ℕ) : (u^t)^5=(u^5)^t := by rw [←pow_mul,Nat.mul_comm,pow_mul]
  rw [mul_pow,power 32,power 97] at p
  by_contra! far
  have basepow : (2^8)^A≤(2^B)^5 := by
    rw [←pow_mul,←pow_mul,Nat.mul_comm B]
    exact Nat.pow_le_pow_right (by decide) far
  have lo:=(Nat.mul_le_mul_right ((32^5)^A) basepow).trans p
  rw [←mul_pow] at lo
  exact (not_lt_of_ge lo) (Nat.pow_lt_pow_left (by decide : 97^5<2^8*32^5) ap.ne')

/-- A single anchored odd start in a computable small box must avoid the
8/5 prefix crossing at *all* horizons, not just until its first return.
This filter only uses ordinary trajectory statistics, not a stopping or
convergence conjecture. -/
theorem anchor_crossing_obstruction {A B n k g : ℕ} (hn : 0<n) (hk : 0<k) (ret : iterate k n=n)
    (ns : ¬Standard n) (oa : oddSteps (trace k n)=A*g) (he : halves (trace k n)=B*g) :
    ∃s<k, let x:=iterate s n
      x%2=1 ∧ x≤anchorCut A ∧ ∀j,5*halves (trace j x)≤8*oddSteps (trace j x) := by
  obtain ⟨s,sk,odd,pre,bound⟩:=sharp_anchor hn hk ret oa he
  let x:=iterate s n
  have nz:=cycle_has_odd hn hk ret;rw [oa] at nz
  have ap :=Nat.pos_of_mul_pos_right nz
  have gap : 3^A<2^B := by
    have h:=pow_gap hn hk ret;rw [oa,he,pow_mul,pow_mul] at h
    by_contra! small;exact (not_lt_of_ge (Nat.pow_le_pow_left small g)) h
  have xc : iterate k x=x := by dsimp [x];rw [←iter_add,Nat.add_comm,iter_add,ret]
  obtain ⟨a0,b0⟩:=rotated_counts_at ret s
  have zero : slopeDrift A B k x=0 := by dsimp only [slopeDrift,x];rw [a0,b0,oa,he];push_cast;ring
  have full:=anchor_forever hk xc zero pre
  have sl:=slope_below_eight_fifths hn hk ret ns oa he
  refine ⟨s,sk,odd,cap_at_first ap gap bound,?_⟩
  intro j
  apply (Nat.mul_le_mul_left_iff ap).mp
  have lo:=Nat.mul_le_mul_left 5 (full j)
  have up:=Nat.mul_le_mul_right (oddSteps (trace j x)) sl.le
  nlinarith only [lo,up]

end CollatzLib.CycleShape
