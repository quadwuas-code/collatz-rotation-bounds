import CollatzLib.FiveRunCore
namespace CollatzLib.CycleShape.FiveRuns
open Collatz RankRate
namespace Circuit
variable {a b m:Nat}

/-- A price witness in terms of true counters, integer quotient magnitudes
and true logarithmic endpoint heights, not proxy coordinates. -/
def SmallEndpoint (c:Circuit a b m):Prop:=
  ∃j,j < 5 ∧ ∃t,t ≤ 1 ∧
    let p:=c.pane j
    let n:=c.pane ((j+1)%5)
    let g:=height p.q.natAbs
    let h:=height n.q.natAbs
    let u:=height (start n t)
    1000*(g+h+2*u)+(a:ℝ) <
      1000*max (alpha*p.len+g) (max ((extra p (1-t):ℝ)+n.fee+h) (((p.dx:ℝ)+p.dy)+u))

theorem price_endpoint (c:Circuit a b m)(near:2^b ≤ 2*3^a)(mp:0 < m)(tau:Nat)
    (price:∃v∈priceRows (c.shape tau),val v c.chart < 0):c.SmallEndpoint:=by
  obtain ⟨v,h,neg⟩:=price
  obtain ⟨j,jh,w⟩:=List.mem_flatMap.mp h
  have j5:=List.mem_range.mp jh
  let k:=(j+1)%5
  have k5:k < 5:=Nat.mod_lt _ (by decide)
  obtain ⟨pair,hpair,which⟩:=List.mem_flatMap.mp w
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hpair
  have part (t:Nat)(t2:t ≤ 1)(w: v∈[R j+G j,pay (c.shape tau) j (1-t)+F k+G k,jump j+phase (c.shape tau) t k].map
      (fun f=>scale 1000 (G j+G k+scale 2 (phase (c.shape tau) t k+gap)-f)+lap)):
      let p:=c.pane j
      let n:=c.pane k
      let g:=height p.q.natAbs
      let h:=height n.q.natAbs
      let u:=height (start n t)
      1000*(g+h+2*u)+(a:ℝ) < 1000*max (alpha*p.len+g) (max ((extra p (1-t):ℝ)+n.fee+h) (((p.dx:ℝ)+p.dy)+u)):=by
    obtain ⟨f,fp,fe⟩:=List.mem_map.mp w
    rw [←fe,val_add,val_scale,val_sub,val_add,val_add,val_scale,val_add,coord_G,coord_G,coord_gap,lap_value] at neg
    have strip:=c.phase_strip near tau t k t2 k5.le
    have hm:=height_nonneg mp
    have op:1-t ≤ 1:=Nat.sub_le _ _
    dsimp only
    have h1:=le_max_left (alpha*(c.pane j).len+height (c.pane j).q.natAbs)
      (max ((extra (c.pane j) (1-t):ℝ)+(c.pane k).fee+height (c.pane k).q.natAbs)
        (((c.pane j).dx:ℝ)+(c.pane j).dy+height (start (c.pane k) t)))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at fp
    rcases fp with rfl|rfl|rfl
    · rw [val_add,coord_R,coord_G] at neg
      norm_num at neg;linarith [strip.2]
    · rw [val_add,val_add,coord_pay c tau j op,coord_F,coord_G] at neg
      have v2:=le_max_left ((extra (c.pane j) (1-t):ℝ)+(c.pane k).fee+height (c.pane k).q.natAbs)
        (((c.pane j).dx:ℝ)+(c.pane j).dy+height (start (c.pane k) t))
      have up:=le_max_right (alpha*(c.pane j).len+height (c.pane j).q.natAbs)
        (max ((extra (c.pane j) (1-t):ℝ)+(c.pane k).fee+height (c.pane k).q.natAbs) (((c.pane j).dx:ℝ)+(c.pane j).dy+height (start (c.pane k) t)))
      norm_num at neg;linarith [strip.2]
    · rw [val_add,coord_J] at neg
      have v3:=le_max_right ((extra (c.pane j) (1-t):ℝ)+(c.pane k).fee+height (c.pane k).q.natAbs)
        (((c.pane j).dx:ℝ)+(c.pane j).dy+height (start (c.pane k) t))
      have up:=le_max_right (alpha*(c.pane j).len+height (c.pane j).q.natAbs)
        (max ((extra (c.pane j) (1-t):ℝ)+(c.pane k).fee+height (c.pane k).q.natAbs) (((c.pane j).dx:ℝ)+(c.pane j).dy+height (start (c.pane k) t)))
      norm_num at neg;linarith [strip.1,strip.2]
  rcases hpair with hp|hp
  · subst pair;exact ⟨j,j5,0,by decide,part 0 (by decide) which⟩
  · subst pair;exact ⟨j,j5,1,by decide,part 1 (by decide) which⟩
end Circuit
end CollatzLib.CycleShape.FiveRuns
