import CollatzLib.SixActualSave
import CollatzLib.SixActualBounds
import CollatzLib.SixApplyPacket
namespace CollatzLib.CycleShape.FiveRuns.SixPrice.Actual
open Collatz RankRate Circuit Window
variable {a b m:Nat}
def nxt (i:Nat):Nat:=(i+1)%6
theorem nxt_lt (i:Nat):nxt i < 6:=Nat.mod_lt _ (by decide)
noncomputable def linkFee (p n:Panel)(t:Nat):Nat:=extra p (1-t)+n.fee
theorem fee_sum (c:Necklace 6 a b m)(eta:ℝ){i:Nat}(il:i < 6)(t:Nat):
    (dat c eta).pay (bits c) (1-t) i+(dat c eta).F (nxt i)=
    (linkFee (c.pane i) (c.pane (nxt i)) t:ℝ):=by
  rw [toll c eta il (by omega),fee];simp [linkFee]
theorem toll_limit (c:Necklace 6 a b m){i:Nat}(il:i < 6)(t:Nat):
    linkFee (c.pane i) (c.pane (nxt i)) t ≤ 2*b:=by
  have q:=c.fee_cap il (1-t);have nn:=c.fee_cap (nxt_lt i) 0;dsimp only [linkFee];omega
theorem len_limit (c:Necklace 6 a b m){i:Nat}(il:i < 6):(c.pane i).len ≤ a:=by have q:=c.end_cap il;omega

theorem cost1_real (c:Necklace 6 a b m)(eta:ℝ)(i t z:Nat):
    (dat c eta).firstCost (bits c) i t z=height (c.pane i).q.natAbs+height (c.pane (nxt i)).q.natAbs+
      price (c.pane i) ((dat c eta).phase (bits c) t (nxt i)) eta z:=rfl

theorem one_raw (c:Necklace 6 a b m)(near:2^b ≤ 2*3^a)(mc:m ≤ 2^a)(bc:b ≤ 2*a)
    (eta:ℝ)(hl:1 ≤ eta)(i:Fin 6)(t z:Fin 2)(h:Fin (2+z.val))
    (low:1000*((dat c eta).firstCost (bits c) i t z-(dat c eta).firstMag (bits c) i t h)+(dat c eta).period < 0):
    Nonempty (RawPaid a):=by
  let d:=dat c eta;let s:=bits c;let p:=c.pane i;let j:=nxt i;let n:=c.pane j;let u:=start n t
  let f:=linkFee p n t;let U:=d.phase s t j
  have tl:t.val ≤ 1:=by have z:=t.isLt;omega
  have zl:z.val ≤ 1:=by have zz:=z.isLt;omega
  have jl:j < 6:=nxt_lt _
  have sp:p.q≠0:=p.q_ne (c.sep _ i.isLt);have sn:n.q≠0:=n.q_ne (c.sep j jl)
  have qp:=Int.natAbs_pos.mpr sp;have qn:=Int.natAbs_pos.mpr sn
  have up:0 < u:=by have o:=start_odd n t;dsimp only [u];omega
  have st:U ≤ height u ∧ height u ≤ U+1:=strip c eta near tl jl.le
  have ux:height u ≤ U+eta:=by linarith only [st.2,hl]
  let V:=(lastMon f n).size*factors (oneBody p u z)
  let H:=(pick1 p n u z f h).val.natAbs
  have vc:height V ≤ d.firstCost s i t z:=by
    rw [show d.firstCost s i t z=height p.q.natAbs+height n.q.natAbs+price p U eta z from cost1_real c eta i t z]
    exact cost_one p n f up qp qn U eta ux
  have vp:0 < V:=by dsimp only [V];rw [last_size,one_factors];exact Nat.mul_pos qn (Nat.mul_pos (short_fold p up) qp)
  have hp:0 < H:=by
    apply mono_pos;have mt:=pick1_in p n u z f h
    rcases List.mem_cons.mp mt with eq|mem
    · rw [eq,last_size];exact qn
    · exact one_pos p up qp z mem
  have mag:d.firstMag s i t h ≤ height H:=by
    dsimp only [H];rcases h with ⟨v,vl⟩
    rcases v with (_|_|v)
    · exact (first_log p qp).symm.le
    · change d.pay s (1-t.val) i+d.F j+height n.q.natAbs ≤ height (lastMon f n).val.natAbs
      rw [show d.pay s (1-t.val) i+d.F j=(f:ℝ) from fee_sum c eta i.isLt t,last_log _ _ qn]
    · have sz:z.val≠0:=by omega
      change (Window.jump p:ℝ)+U ≤ height (bigTerm p u z).val.natAbs
      rw [big_abs,if_neg sz,height_pow2 up];linarith only [st.1]
  have raw:2^a*V^1000 < H^1000:=by
    apply reflects_price vp hp vc mag
    rw [period] at low;exact low
  have ff:f ≤ 4*a:=by have e:=toll_limit c i.isLt t;change f ≤ 2*b at e;omega
  apply assemble_one (h:=h.val) up (c.end_coprime _ i.isLt t) sp sn (c.four_terms _ i.isLt t tl)
    (c.upper2a mc jl tl) (c.upper_gap mc i.isLt) (c.upper_gap mc jl) (len_limit c i.isLt) _ ff raw
  exact (c.jump_cap i.isLt).trans bc
end CollatzLib.CycleShape.FiveRuns.SixPrice.Actual
