import CollatzLib.FiveRunStrip
namespace CollatzLib.CycleShape.FiveRuns
open Collatz RankRate
namespace Circuit
variable {a b m:Nat}

theorem coordinate_nonneg (c:Circuit a b m)(mp:0 < m)(i:Fin 28):0 ≤ c.chart i:=by
  have al:0 ≤ alpha:=by linarith only [alpha_bracket.1]
  have xx:0 < (c.pane 0).x:=by have z:=(c.pane 0).ox;omega
  have yy:0 < (c.pane 0).y:=by have z:=(c.pane 0).oy;omega
  dsimp only [chart]
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · positivity
  · positivity
  · positivity
  · positivity
  · exact height_nonneg xx
  · exact height_nonneg yy
  · linarith only [height_nonneg mp]
  · have j:i.val-23 < 5:=by have z:=i.isLt;omega
    exact height_nonneg (Int.natAbs_pos.mpr ((c.pane _).q_ne (c.sep _ j)))

theorem min_charge (c:Circuit a b m)(near:2^b ≤ 2*3^a)(mp:0 < m)(tau j t:Nat)
    (j5:j < 5)(t2:t ≤ 1)(hit:∃z,z < (c.pane j).len ∧ hopIter z (start (c.pane j) t)=m):
    val (phase (c.shape tau) t j) c.chart ≤ (c.pane j).excess+height m:=by
  obtain ⟨z,zl,atmin⟩:=hit;have ok:=(c.pane j).min_toll (m:=m) zl
  have startp:0 < start (c.pane j) t:=by have h:=start_odd (c.pane j) t;omega
  have bound:start (c.pane j) t ≤ 2^(c.pane j).excess*m:=by
    by_cases eq:t=0
    · simp only [start,if_pos eq] at atmin ⊢;exact ok.1 atmin
    · simp only [start,if_neg eq] at atmin ⊢;exact ok.2 atmin
  have l:=height_mono startp bound;rw [height_pow2 mp] at l
  exact (c.phase_strip near tau t j t2 j5.le).1.trans l

theorem real_core (c:Circuit a b m)(near:2^b ≤ 2*3^a)(mp:0 < m)(tau:Nat)(t5:tau < 5)
    (ymin:∃z,z < (c.pane tau).len ∧ hopIter z (c.pane tau).y=m)
    (big:1048576*(height m+2) ≤ (a:ℝ)):
    ∀v∈coreRows (c.shape tau),0 ≤ val v c.chart:=by
  intro v hv
  have alphaL (j:Nat):19*((c.pane j).len:ℝ) ≤ 12*(alpha*(c.pane j).len) ∧
      17*(alpha*(c.pane j).len) ≤ 27*(c.pane j).len:=by
    have z:0 ≤ ((c.pane j).len:ℝ):=by positivity
    constructor
    · calc _ ≤ (12*alpha)*((c.pane j).len:ℝ):=mul_le_mul_of_nonneg_right alpha_bracket.1 z
           _=_:=by ring
    · calc _=(17*alpha)*((c.pane j).len:ℝ):=by ring
           _ ≤ _:=mul_le_mul_of_nonneg_right alpha_bracket.2 z
  have yn:=c.min_charge near mp tau tau 1 t5 (by decide) ymin
  have xn:=c.min_charge near mp tau 0 0 (by decide) (by decide) c.minX
  have xc:=c.closed_strip near tau 0 (by decide)
  have yc:=c.closed_strip near tau 1 (by decide)
  have hm:=height_nonneg mp
  have non (j t:Nat)(j5:j < 5)(t2:t ≤ 1):0 ≤ val (phase (c.shape tau) t j) c.chart+(height m+2):=by
    have odd:=start_odd (c.pane j) t
    have q:=height_nonneg (show 0 < start (c.pane j) t by omega)
    have h:=(c.phase_strip near tau t j t2 j5.le).2
    linarith
  dsimp only at xc yc
  simp only [coreRows,List.mem_append] at hv
  rcases hv with (h|h)|h
  · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp h
    exact (val_u_lt i (List.mem_range.mp hi) c.chart) ▸ c.coordinate_nonneg mp _
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [val_sub,val_add,val_scale,coord_E,coord_gap,lap_value,shape,Int.cast_ofNat] at * <;> linarith
  · obtain ⟨j,jh,h⟩:=List.mem_flatMap.mp h
    have j5:=List.mem_range.mp jh;have a1:=alphaL j;have n0:=non j 0 j5 (by decide);have n1:=non j 1 j5 (by decide)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl <;> simp only [val_sub,val_add,val_scale,coord_R,coord_L,coord_gap,Int.cast_ofNat] <;> linarith
end Circuit
end CollatzLib.CycleShape.FiveRuns
