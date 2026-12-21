import CollatzLib.ThreeLapLocal
namespace CollatzLib.CycleShape.FiveRuns
open Collatz TurnSpread RankRate
noncomputable def height (x:Nat):ℝ:=Real.log (x:ℝ)/Real.log 2
theorem dilate_weak (j x:Nat):3^j*x≤2^hopTime j x*hopIter j x:=by
  cases j with
  | zero=>simp [hopTime,hopIter]
  | succ j=>exact (hop_strict_dilation (Nat.succ_pos j) x).le

theorem rotated_return_time {a x:Nat}(ret:hopIter a x=x)(k:Nat):
    hopIter a (hopIter k x)=hopIter k x ∧ hopTime a (hopIter k x)=hopTime a x:=by
  have eq:=congrArg (fun n=>hopIter n x) (Nat.add_comm a k)
  have ct:=congrArg (fun n=>hopTime n x) (Nat.add_comm a k)
  change hopIter (a+k) x=hopIter (k+a) x at eq
  change hopTime (a+k) x=hopTime (k+a) x at ct
  rw [(hop_chain a k x).1,(hop_chain k a x).1,ret] at eq
  rw [(hop_chain a k x).2,(hop_chain k a x).2,ret] at ct
  exact ⟨eq.symm,by omega⟩

theorem prefix_cone {a x:Nat}(ret:hopIter a x=x)(near:2^(hopTime a x)≤2*3^a)
    {j:Nat}(ja:j≤a):
    3^j*x≤2^hopTime j x*hopIter j x ∧ 2^hopTime j x*hopIter j x≤2*(3^j*x):=by
  let s:=a-j;let y:=hopIter j x;let t:=hopTime j x;let u:=hopTime s y
  have js:j+s=a:=Nat.add_sub_of_le ja
  have fin:hopIter s y=x:=by dsimp only [y];rw [←(hop_chain ..).1,js,ret]
  have clock:t+u=hopTime a x:=by dsimp only [t,u,y];rw [←(hop_chain ..).2,js]
  have end_:=dilate_weak s y;rw [fin] at end_
  refine ⟨dilate_weak j x,?_⟩
  apply (Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide:0<3) (n:=s))).mp
  calc
    3^s*(2^t*y)=2^t*(3^s*y):=by ring
    _≤2^t*(2^u*x):=Nat.mul_le_mul_left _ end_
    _=2^(hopTime a x)*x:=by rw [←Nat.mul_assoc,←Nat.pow_add,clock]
    _≤(2*3^a)*x:=Nat.mul_le_mul_right _ near
    _=3^s*(2*(3^j*x)):=by rw [←js,Nat.pow_add];ring

/-- Exact one-bit error shared by the *entire* prefix from either
synchronized track, not one new error for every equality of exponents. -/
theorem prefix_log_strip {a x:Nat}(odd:x%2=1)(ret:hopIter a x=x)(near:2^hopTime a x≤2*3^a)
    {j:Nat}(ja:j≤a):
    let proxy:=height x+alpha*j-hopTime j x
    proxy≤height (hopIter j x) ∧ height (hopIter j x)≤proxy+1:=by
  let y:=hopIter j x;let t:=hopTime j x
  have xp:0<(x:ℝ):=by exact_mod_cast (show 0<x by omega)
  have op:= (hop_bridge j x odd).2.2.1
  have yp:0<(y:ℝ):=by exact_mod_cast (show 0<y by dsimp only [y];omega)
  have d:=prefix_cone ret near ja
  have lo:(3:ℝ)^j*(x:ℝ)≤2^t*(y:ℝ):=by exact_mod_cast d.1
  have up:(2:ℝ)^t*(y:ℝ)≤2*(3^j*(x:ℝ)):=by exact_mod_cast d.2
  have ll:=Real.log_le_log (by positivity) lo;have uu:=Real.log_le_log (by positivity) up
  rw [Real.log_mul (by positivity) xp.ne',Real.log_mul (by positivity) yp.ne',Real.log_pow,Real.log_pow] at ll
  rw [Real.log_mul (by positivity) yp.ne',Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) xp.ne',Real.log_pow,Real.log_pow] at uu
  change height x+alpha*j-(t:ℝ)≤height y ∧ height y≤height x+alpha*j-(t:ℝ)+1
  dsimp only [height,alpha];have lg:=Real.log_pos (by norm_num:(1:ℝ)<2)
  constructor <;> field_simp [lg.ne'] <;> linarith only [ll,uu]

/-- For either of the two tracks, if its minimum occurs strictly before
the last, differing valuation has been paid, the matching excess alone
bounds the cost of the block's initial height. -/
theorem minimum_inside {x m u t f:Nat}(odd:x%2=1)(tu:t≤u)(fp:0<f)(atMin:hopIter t x=m):
    x≤2^(hopTime u x+f-(u+1))*m:=by
  let E:=hopTime u x+f-(u+1);let z:=hopIter t x
  have oz:z%2=1:=(hop_bridge t x odd).2.2.1
  have rem:=clock_length (oddWord (u-t) z)
  rw [oddWord_length,oddWord_clock _ _ oz] at rem
  have add:= (hop_chain t (u-t) x).2
  rw [Nat.add_sub_of_le tu] at add
  have ht:hopTime t x≤t+E:=by dsimp only [E,z] at *;omega
  have p:=dilate_weak t x;rw [atMin] at p
  apply (Nat.mul_le_mul_left_iff (Nat.two_pow_pos t)).mp
  calc 2^t*x≤3^t*x:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
       _ ≤ 2^hopTime t x*m:=p
       _ ≤ 2^(t+E)*m:=Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)
       _ = 2^t*(2^E*m):=by rw [Nat.pow_add];ring
end CollatzLib.CycleShape.FiveRuns
