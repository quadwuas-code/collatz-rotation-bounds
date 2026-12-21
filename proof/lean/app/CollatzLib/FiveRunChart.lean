import CollatzLib.FiveRunPrefix
import CollatzLib.FiveRunEval
namespace CollatzLib.CycleShape.FiveRuns
open Collatz RankRate
namespace Circuit
variable {a b m:Nat}
noncomputable def chart (c:Circuit a b m):Point:=fun i=>
  let j:=i.val
  if j<5 then (c.pane j).len
  else if j<10 then (c.pane (j-5)).excess
  else if j<15 then alpha*(c.pane (j-10)).len
  else if j<20 then (c.pane (j-15)).dx+(c.pane (j-15)).dy
  else if j=20 then height (c.pane 0).x
  else if j=21 then height (c.pane 0).y
  else if j=22 then height m+2
  else height (c.pane (j-23)).q.natAbs
noncomputable def flag (p:Panel):Nat:=if p.dx=0 then 1 else 0
noncomputable def shape (c:Circuit a b m)(tau:Nat):Pattern:=
  ⟨(List.range 5).map (fun j=>flag (c.pane j)),tau⟩
theorem shape_len (c:Circuit a b m)(tau:Nat):(c.shape tau).signs.length=5:=by simp [shape]
theorem shape_bits (c:Circuit a b m)(tau:Nat):∀e∈(c.shape tau).signs,e=0 ∨ e=1:=by
  intro e h;obtain ⟨j,_,rfl⟩:=List.mem_map.mp h;dsimp only [flag];split <;> simp
theorem side_eq (c:Circuit a b m)(tau j:Nat):side (c.shape tau) j=flag (c.pane j):=by
  have h:j%5<5:=Nat.mod_lt _ (by decide)
  simp [side,shape,List.getElem?_eq_getElem,h,c.wrap]
theorem coord_L (c:Circuit a b m)(j:Nat):val (L j) c.chart=((c.pane j).len:ℝ):=by
  have h:j%5<5:=Nat.mod_lt _ (by decide)
  rw [L,val_u_lt _ (by omega)];simp [chart,h,c.wrap]
theorem coord_E (c:Circuit a b m)(j:Nat):val (E j) c.chart=((c.pane j).excess:ℝ):=by
  have h:j%5<5:=Nat.mod_lt _ (by decide)
  rw [E,val_u_lt _ (by omega)];simp [chart,show ¬5+j%5<5 by omega,show 5+j%5<10 by omega,c.wrap]
theorem coord_R (c:Circuit a b m)(j:Nat):val (R j) c.chart=alpha*(c.pane j).len:=by
  have h:j%5<5:=Nat.mod_lt _ (by decide)
  rw [R,val_u_lt _ (by omega)];simp [chart,show ¬10+j%5<5 by omega,show ¬10+j%5<10 by omega,show 10+j%5<15 by omega,c.wrap]
theorem coord_J (c:Circuit a b m)(j:Nat):val (jump j) c.chart=((c.pane j).dx:ℝ)+(c.pane j).dy:=by
  have h:j%5<5:=Nat.mod_lt _ (by decide)
  rw [jump,val_u_lt _ (by omega)];simp [chart,show ¬15+j%5<5 by omega,show ¬15+j%5<10 by omega,show ¬15+j%5<15 by omega,show 15+j%5<20 by omega,c.wrap]
theorem coord_G (c:Circuit a b m)(j:Nat):val (G j) c.chart=height (c.pane j).q.natAbs:=by
  have h:j%5<5:=Nat.mod_lt _ (by decide)
  rw [G,val_u_lt _ (by omega)];simp [chart,show ¬23+j%5<5 by omega,show ¬23+j%5<10 by omega,show ¬23+j%5<15 by omega,show ¬23+j%5<20 by omega,show 23+j%5≠20 by omega,show 23+j%5≠21 by omega,show 23+j%5≠22 by omega,c.wrap]
theorem coord_I (c:Circuit a b m){t:Nat}(h:t≤1):val (init t) c.chart=height (start (c.pane 0) t):=by
  interval_cases t <;> rw [init,val_u_lt _ (by decide)] <;> simp [chart,start]
theorem coord_gap (c:Circuit a b m):val gap c.chart=height m+2:=by
  rw [gap,val_u_lt _ (by decide)];simp [chart]
theorem coord_F (c:Circuit a b m)(j:Nat):val (F j) c.chart=((c.pane j).fee:ℝ):=by
  rw [F,val_add,coord_L,coord_E,←Nat.cast_add,(c.pane j).len_fee]
theorem coord_pay (c:Circuit a b m)(tau j:Nat){t:Nat}(h:t≤1):
    val (pay (c.shape tau) j t) c.chart=(extra (c.pane j) t:ℝ):=by
  unfold pay;rw [side_eq]
  rcases (c.pane j).extras with ⟨z,y⟩|⟨x,z⟩
  · interval_cases t <;> simp [flag,extra,z,coord_J,val_zero]
  · interval_cases t <;> simp [flag,extra,z,x.ne',coord_J,val_zero]
end Circuit
end CollatzLib.CycleShape.FiveRuns
