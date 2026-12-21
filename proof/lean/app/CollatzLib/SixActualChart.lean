import CollatzLib.SixAtlas
import CollatzLib.FiveRunCore
namespace CollatzLib.CycleShape.FiveRuns.SixPrice
open Collatz RankRate Circuit
namespace Actual
variable {a b m:Nat}
noncomputable def bit (p:Panel):Nat:=if p.dx=0 then 1 else 0
noncomputable def bits (c:Necklace 6 a b m):List Nat:=(List.range 6).map (fun i=>bit (c.pane i))
noncomputable def dat (c:Necklace 6 a b m)(h:ℝ):Data where
  L i:=(c.pane i).len
  E i:=(c.pane i).excess
  R i:=alpha*(c.pane i).len
  J i:=((c.pane i).dx+(c.pane i).dy:Nat)
  G i:=height (c.pane i).q.natAbs
  x:=height (c.pane 0).x
  y:=height (c.pane 0).y
  eta:=h

theorem lookup (c:Necklace 6 a b m){i:Nat}(il:i < 6):((bits c)[i]?).getD 0=bit (c.pane i):=by
  simp [bits,List.getElem?_eq_getElem,il]
theorem fee (c:Necklace 6 a b m)(h:ℝ)(i:Nat):(dat c h).F i=(c.pane i).fee:=by
  change ((c.pane i).len:ℝ)+(c.pane i).excess=(c.pane i).fee;exact_mod_cast (c.pane i).len_fee
theorem toll (c:Necklace 6 a b m)(h:ℝ){i t:Nat}(il:i < 6)(ts:t≤1):
    (dat c h).pay (bits c) t i=extra (c.pane i) t:=by
  rw [Data.pay,lookup c il];rcases (c.pane i).extras with ⟨dx,dy⟩|⟨dx,dy⟩ <;> interval_cases t <;>
    simp_all [bit,dat,extra] <;> try omega

theorem phase_id (c:Necklace 6 a b m)(h:ℝ){t j:Nat}(ts:t≤1)(js:j≤6):
    (dat c h).phase (bits c) t j=height (start (c.pane 0) t)+alpha*c.steps j-c.ticks t j:=by
  induction j with
  | zero=>by_cases z:t=0 <;> simp [Data.phase,dat,start,Necklace.steps,Necklace.ticks,z]
  | succ j ih=>
    have jl:j < 6:=by omega
    rw [Data.phase,ih jl.le,fee,toll c h jl ts]
    rw [show c.steps (j+1)=c.steps j+(c.pane j).len from Finset.sum_range_succ ..,
      show c.ticks t (j+1)=c.ticks t j+((c.pane j).fee+extra (c.pane j) t) from Finset.sum_range_succ ..]
    change _+(alpha*(c.pane j).len)-(c.pane j).fee-extra (c.pane j) t=_
    push_cast;ring

theorem strip (c:Necklace 6 a b m)(h:ℝ)(near:2^b≤2*3^a){t j:Nat}(ts:t≤1)(js:j≤6):
    (dat c h).phase (bits c) t j≤height (start (c.pane j) t) ∧
    height (start (c.pane j) t)≤(dat c h).phase (bits c) t j+1:=by
  rw [phase_id c h ts js];exact c.strip near t j js
theorem period (c:Necklace 6 a b m)(h:ℝ):(dat c h).period=a:=by
  have q:=c.period
  change ((c.pane 0).len:ℝ)+(c.pane 1).len+(c.pane 2).len+(c.pane 3).len+(c.pane 4).len+(c.pane 5).len=a
  norm_num [Finset.sum_range_succ] at q;exact_mod_cast q
theorem charge (c:Necklace 6 a b m)(h:ℝ)(near:2^b≤2*3^a)(mp:0 < m){j t:Nat}(jl:j < 6)(ts:t≤1)
    (hit:∃r,r < (c.pane j).len ∧ hopIter r (start (c.pane j) t)=m):
    (dat c h).phase (bits c) t j ≤ (c.pane j).excess+height m:=by
  obtain ⟨r,rl,x⟩:=hit;have hl:=(c.pane j).min_toll (m:=m) rl
  have y:start (c.pane j) t≤2^(c.pane j).excess*m:=by
    by_cases eq:t=0
    · rw [start,if_pos eq] at x ⊢;exact hl.1 x
    · rw [start,if_neg eq] at x ⊢;exact hl.2 x
  have p:0 < start (c.pane j) t:=by have z:=start_odd (c.pane j) t;omega
  have z:=height_mono p y;rw [height_pow2 mp] at z;exact (strip c h near ts jl.le).1.trans z
end Actual
end CollatzLib.CycleShape.FiveRuns.SixPrice
