import CollatzLib.FiveRunChart
namespace CollatzLib.CycleShape.FiveRuns
open Collatz RankRate
namespace Circuit
variable {a b m:Nat}

theorem lap_value (c:Circuit a b m):val lap c.chart=a:=by
  have z (j:Nat):val ((List.range j).map L).sum c.chart=(c.steps j:ℝ):=by
    induction j with
    | zero=>simp [steps,val_zero]
    | succ j ih=>
      rw [List.range_succ,List.map_append,List.sum_append,val_add]
      simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,coord_L,ih]
      simp [steps,Finset.sum_range_succ]
  exact (z 5).trans (congrArg Nat.cast c.period)
theorem coord_phase (c:Circuit a b m)(tau j:Nat){t:Nat}(t2:t ≤ 1):
    val (phase (c.shape tau) t j) c.chart=
    height (start (c.pane 0) t)+alpha*c.steps j-c.ticks t j:=by
  induction j with
  | zero=>simp [phase,val_add,val_zero,c.coord_I t2,steps,ticks]
  | succ j ih=>
    have app:phase (c.shape tau) t (j+1)=phase (c.shape tau) t j+
        (R j-F j-pay (c.shape tau) j t):=by
      simp [phase,List.range_succ,add_assoc]
    rw [app,val_add,val_sub,val_sub,coord_R,coord_F,coord_pay c tau j t2,ih]
    dsimp only [steps,ticks,extra]
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    push_cast;ring

theorem phase_strip (c:Circuit a b m)(near:2^b ≤ 2*3^a)(tau t j:Nat)(t2:t ≤ 1)(jl:j ≤ 5):
    val (phase (c.shape tau) t j) c.chart ≤ height (start (c.pane j) t) ∧
    height (start (c.pane j) t) ≤ val (phase (c.shape tau) t j) c.chart+1:=by
  rw [c.coord_phase tau j t2];exact c.strip near t j jl
theorem closed_strip (c:Circuit a b m)(near:2^b ≤ 2*3^a)(tau t:Nat)(t2:t ≤ 1):
    let V:=fun j=>val (phase (c.shape tau) t j) c.chart
    V 5 ≤ V 0 ∧ V 0 ≤ V 5+1:=by
  let s:=c.shape tau
  have q:=c.phase_strip near tau t 5 t2 le_rfl
  have zero:val (phase s t 0) c.chart=height (start (c.pane 0) t):=by
    simp [s,phase,val_add,val_zero,c.coord_I t2]
  have back:c.pane 5=c.pane 0:=(c.wrap 5).symm
  dsimp only;rw [zero];rw [back] at q;exact q
theorem signed_strip (c:Circuit a b m)(near:2^b ≤ 2*3^a)(mp:0 < m)(tau j:Nat)(jl:j < 5):
    0 ≤ val (choice (c.shape tau) j).1 c.chart ∨ 0 ≤ val (choice (c.shape tau) j).2 c.chart:=by
  have q:=p_height_toll (c.pane j) (c.sep _ jl)
  have x:height (c.pane j).x ≤ val (phase (c.shape tau) 0 j) c.chart+1:=(c.phase_strip near tau 0 j (by decide) jl.le).2
  have y:height (c.pane j).y ≤ val (phase (c.shape tau) 1 j) c.chart+1:=(c.phase_strip near tau 1 j (by decide) jl.le).2
  have mn:=height_nonneg mp
  simp only [choice,val_sub,val_add,coord_gap,coord_G,coord_F]
  rcases q with q|q
  · left;linarith
  · right;linarith

theorem alpha_bracket:19 ≤ 12*alpha ∧ 17*alpha ≤ 27:=by
  have lo:Real.log ((2:ℝ)^19) ≤ Real.log ((3:ℝ)^12):=Real.log_le_log (by positivity) (by norm_num)
  have hi:Real.log ((3:ℝ)^17) ≤ Real.log ((2:ℝ)^27):=Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at lo hi
  have d:=Real.log_pos (by norm_num:(1:ℝ) < 2)
  dsimp only [alpha];constructor <;> field_simp [d.ne'] <;> norm_num at lo hi ⊢ <;> linarith
end Circuit
end CollatzLib.CycleShape.FiveRuns
