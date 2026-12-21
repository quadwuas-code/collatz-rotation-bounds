import CollatzLib.SixActualChart
import CollatzLib.FiveRunActual
namespace CollatzLib.CycleShape.FiveRuns.SixPrice
open Collatz RankRate RankCost Circuit
set_option maxRecDepth 16000
namespace Actual
variable {a b m:Nat}
def allowance (a:Nat):Nat:=157*(a.log2+1)+637

theorem budget (f:ClockFacts a b m)(mp:0 < m)(long:2^40≤a):
    height m+2≤(allowance a:ℝ) ∧ 1048576*allowance a≤a ∧ 6*a < 2^allowance a:=by
  let H:=157*(a.log2+1)+631
  have natcap:m≤2^H:=(Nat.le_succ _).trans f.bits
  have logcap:=height_mono mp natcap
  have powh:height (2^H)=H:=by
    have h:=height_pow2 (x:=1) (by decide) H
    rw [Nat.mul_one,show height 1=0 by simp only [height,Nat.cast_one,Real.log_one,zero_div],add_zero] at h
    exact h
  rw [powh] at logcap
  have plus:allowance a=H+6:=by dsimp only [H,allowance]
  have grow (j:Nat)(j40:40≤j):1048576*(157*(j+1)+637)≤2^j:=by
    induction j,j40 using Nat.le_induction with
    | base=>decide
    | succ j hj ih=>rw [Nat.pow_succ];omega
  have lo:40≤a.log2:=(Nat.le_log2 f.apos.ne').mpr long
  have small:a < 2^(a.log2+1):=Nat.lt_log2_self
  refine ⟨?_,(grow _ lo).trans (Nat.log2_self_le f.apos.ne'),?_⟩
  · rw [plus,Nat.cast_add];norm_num;linarith
  · calc 6*a < 2^(a.log2+1)*8:=by omega
         _=2^((a.log2+1)+3):=by rw [pow_add 2 (a.log2+1) 3];rfl
         _≤2^allowance a:=Nat.pow_le_pow_right (by decide) (by dsimp only [allowance];omega)

theorem core (c:Necklace 6 a b m)(near:2^b≤2*3^a)(mp:0 < m)(h:ℝ)
    (big:1048576*h≤a)(hm:height m+2≤h){tau:Nat}(tl:tau < 6)
    (ymin:∃r,r < (c.pane tau).len ∧ hopIter r (c.pane tau).y=m):
    (dat c h).Core (bits c) tau:=by
  have hm0:=height_nonneg mp
  have h1:1≤h:=by linarith
  have ap:0 < a:=by have k:=c.shift_lt;omega
  have al:0≤alpha:=by linarith only [alpha_bracket.1]
  have op (t j:Nat):0 < start (c.pane j) t:=by have z:=start_odd (c.pane j) t;omega
  have closed (t:Nat)(ts:t≤1):
      (dat c h).phase (bits c) t 6≤(dat c h).phase (bits c) t 0 ∧
      (dat c h).phase (bits c) t 0≤(dat c h).phase (bits c) t 6+1:=by
    have v:=strip c h near ts (show 6≤6 by decide)
    have z:(dat c h).phase (bits c) t 0=height (start (c.pane 0) t):=by by_cases z:t=0 <;> simp [dat,Data.phase,start,z]
    rw [z];rwa [show c.pane 6=c.pane 0 from (c.wrap 6).symm] at v
  have x:=charge c h near mp (j:=0) (t:=0) (by decide) (by decide) c.minX
  have y:=charge c h near mp tl (t:=1) (by decide) ymin
  have len (i:Nat):0≤((c.pane i).len:ℝ):=by positivity
  refine ⟨?_,fun i _=>len i,?_,?_,?_,?_,height_nonneg (op 0 0),height_nonneg (op 1 0),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [period];exact_mod_cast ap
  · intro i _;change 0≤((c.pane i).excess:ℝ);positivity
  · intro i _;exact mul_nonneg al (len _)
  · intro i _;change 0≤(((c.pane i).dx+(c.pane i).dy:Nat):ℝ);positivity
  · intro i il;exact height_nonneg (Int.natAbs_pos.mpr ((c.pane i).q_ne (c.sep i il)))
  · change 0≤h;linarith
  · rw [period];change 0≤(a:ℝ)-1048576*h;linarith
  · change 0≤((c.pane 0).excess:ℝ)+h-_;linarith only [hm,x]
  · change 0≤((c.pane tau).excess:ℝ)+h-_;linarith only [hm,y]
  · intro t ts;linarith only [(closed t ts).1]
  · intro t ts;change 0≤_ - _ + h;linarith only [(closed t ts).2,h1]
  · intro i _;change 0≤12*(alpha*(c.pane i).len)-19*(c.pane i).len
    linarith only [mul_le_mul_of_nonneg_right alpha_bracket.1 (len i)]
  · intro i _;change 0≤27*(c.pane i).len-17*(alpha*(c.pane i).len)
    linarith only [mul_le_mul_of_nonneg_right alpha_bracket.2 (len i)]
  · intro i il t ts;change 0≤_+h
    linarith only [(strip c h near ts il.le).2,height_nonneg (op t i),h1]
  · intro i il;rw [fee]
    have u:=p_height_toll (c.pane i) (c.sep i il)
    have xx:height (c.pane i).x≤(dat c h).phase (bits c) 0 i+1:=(strip c h near (by decide) il.le).2
    have yy:height (c.pane i).y≤(dat c h).phase (bits c) 1 i+1:=(strip c h near (by decide) il.le).2
    change 0≤_+h-height (c.pane i).q.natAbs-(c.pane i).fee ∨ 0≤_+h-height (c.pane i).q.natAbs-(c.pane i).fee
    rcases u with u|u
    · left;linarith
    · right;linarith
end Actual
end CollatzLib.CycleShape.FiveRuns.SixPrice
