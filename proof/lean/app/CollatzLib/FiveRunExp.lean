import CollatzLib.FiveRunLocal
namespace CollatzLib.CycleShape.FiveRuns
open Collatz RankRate
theorem height_mul {x y:Nat}(xp:0 < x)(yp:0 < y):height (x*y)=height x+height y:=by
  have px:0 < (x:ℝ):=by exact_mod_cast xp
  have py:0 < (y:ℝ):=by exact_mod_cast yp
  simp only [height,Nat.cast_mul,Real.log_mul px.ne' py.ne',add_div]
theorem height_pow {x:Nat}(xp:0 < x)(n:Nat):height (x^n)=(n:ℝ)*height x:=by
  dsimp only [height];push_cast;rw [Real.log_pow];ring
theorem height_max {x y:Nat}(xp:0 < x)(yp:0 < y):
    height (max x y)=max (height x) (height y):=by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (height_mono xp h)]
  · rw [max_eq_left h,max_eq_left (height_mono yp h)]
theorem height_lt_reflect {x y:Nat}(yp:0 < y)(h:height x < height y):x < y:=by
  by_contra! bad;exact (not_lt_of_ge (height_mono yp bad)) h

namespace Circuit
variable {a b m:Nat}
def RawSaving (c:Circuit a b m):Prop:=
  ∃j,j < 5 ∧ ∃t,t ≤ 1 ∧
    let p:=c.pane j
    let n:=c.pane ((j+1)%5)
    let u:=start n t
    let prod:=p.q.natAbs*n.q.natAbs*u^2
    let H:=max (3^p.len*p.q.natAbs) (max (2^(extra p (1-t)+n.fee)*n.q.natAbs) (2^(p.dx+p.dy)*u))
    2^a*prod^1000 < H^1000

theorem integer_saving (c:Circuit a b m)(small:c.SmallEndpoint):c.RawSaving:=by
  obtain ⟨j,j5,t,t2,sm⟩:=small
  let p:=c.pane j;let k:=(j+1)%5;let n:=c.pane k;let u:=start n t
  have k5:k < 5:=Nat.mod_lt _ (by decide)
  have gp:0 < p.q.natAbs:=Int.natAbs_pos.mpr (p.q_ne (c.sep j j5))
  have gq:0 < n.q.natAbs:=Int.natAbs_pos.mpr (n.q_ne (c.sep k k5))
  have up:0 < u:=by have odd:=start_odd n t;dsimp only [u];omega
  let prod:=p.q.natAbs*n.q.natAbs*u^2
  let W:=3^p.len*p.q.natAbs
  let X:=2^(extra p (1-t)+n.fee)*n.q.natAbs
  let Y:=2^(p.dx+p.dy)*u
  let H:=max W (max X Y)
  have Wp:0 < W:=by dsimp only [W];positivity
  have Xp:0 < X:=by dsimp only [X];positivity
  have Yp:0 < Y:=by dsimp only [Y];positivity
  have Hp:0 < H:=lt_of_lt_of_le Wp (le_max_left ..)
  have pp:0 < prod:=by dsimp only [prod];positivity
  refine ⟨j,j5,t,t2,height_lt_reflect (Nat.pow_pos Hp (n:=1000)) ?_⟩
  change height (2^a*prod^1000) < height (H^1000)
  rw [height_pow2 (Nat.pow_pos pp) a,height_pow pp,height_pow Hp]
  have hP:height prod=height p.q.natAbs+height n.q.natAbs+2*height u:=by
    dsimp only [prod];rw [height_mul (Nat.mul_pos gp gq) (Nat.pow_pos up),height_mul gp gq,height_pow up];norm_num
  have hW:height W=alpha*(p.len:ℝ)+height p.q.natAbs:=by
    dsimp only [W];rw [height_mul (Nat.pow_pos (by decide)) gp,height_pow (by decide:0 < 3)];dsimp only [alpha,height];push_cast;ring
  have hX:height X=(extra p (1-t):ℝ)+n.fee+height n.q.natAbs:=by dsimp only [X];rw [height_pow2 gq];push_cast;rfl
  have hY:height Y=(p.dx:ℝ)+p.dy+height u:=by dsimp only [Y];rw [height_pow2 up];push_cast;rfl
  have hH:=height_max Wp (lt_of_lt_of_le Xp (le_max_left X Y))
  rw [height_max Xp Yp,hW,hX,hY] at hH
  change _ < 1000*max (alpha*p.len+height p.q.natAbs)
      (max ((extra p (1-t):ℝ)+n.fee+height n.q.natAbs) (((p.dx:ℝ)+p.dy)+height u)) at sm
  change (a:ℝ)+1000*height prod < 1000*height H
  rw [hP,hH];linarith only [sm]
end Circuit
end CollatzLib.CycleShape.FiveRuns
