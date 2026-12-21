import CollatzLib.SixActualOne
namespace CollatzLib.CycleShape.FiveRuns.SixPrice.Actual
open Collatz RankRate Circuit Window
variable {a b m:Nat}
theorem two_raw (c:Necklace 6 a b m)(near:2^b ≤ 2*3^a)(mc:m ≤ 2^a)(bc:b ≤ 2*a)
    (e0:Nat)(hl:1 ≤ (e0:ℝ))(lg:6*a < 2^e0)(i:Fin 6)(v w z zz:Fin 2)(h:Fin 4)
    (guard:(dat c e0).eta ≤ (dat c e0).L (nxt i))
    (low:1000*((dat c e0).secondCost (bits c) i v w z zz-(dat c e0).secondMag (bits c) i v w z zz h)+(dat c e0).period < 0):
    Nonempty (RawPaid a):=by
  let eta:ℝ:=e0;let d:=dat c eta;let s:=bits c
  let j:=nxt i;let k:=nxt j;let p:=c.pane i;let n:=c.pane j;let e:=c.pane k
  let u:=start n v;let y:=start e w;let f:=linkFee p n v;let g:=linkFee n e w
  let X:=d.phase s v j;let Y:=d.phase s w k
  have vl:v.val ≤ 1:=by have q:=v.isLt;omega
  have wl:w.val ≤ 1:=by have q:=w.isLt;omega
  have jl:j < 6:=nxt_lt _;have kl:k < 6:=nxt_lt _
  have sp:p.q≠0:=p.q_ne (c.sep _ i.isLt);have sn:n.q≠0:=n.q_ne (c.sep j jl);have se:e.q≠0:=e.q_ne (c.sep k kl)
  have qp:=Int.natAbs_pos.mpr sp;have qe:=Int.natAbs_pos.mpr se
  have up:0 < u:=by have o:=start_odd n v;dsimp only [u];omega
  have yp:0 < y:=by have o:=start_odd e w;dsimp only [y];omega
  have xu:X ≤ height u ∧ height u ≤ X+1:=strip c eta near vl jl.le
  have yy:Y ≤ height y ∧ height y ≤ Y+1:=strip c eta near wl kl.le
  have h1:1 ≤ eta:=hl
  let V:=(lastMon (f+g) e).size*factors (twoBody p n u y z zz f)
  let H:=(pick2 p n e u y z zz f g h).val.natAbs
  have vc:height V ≤ d.secondCost s i v w z zz:=by
    change height V ≤ height p.q.natAbs+height e.q.natAbs+price p X eta z+price n Y eta zz
    exact cost_two p n e f g up yp qp qe X Y eta (by linarith only [xu.2,h1]) (by linarith only [yy.2,h1])
  have vp:0 < V:=by dsimp only [V];rw [last_size,two_factors];exact Nat.mul_pos qe (Nat.mul_pos (short_fold n yp) (Nat.mul_pos (short_fold p up) qp))
  have hp:0 < H:=by
    apply mono_pos;have mt:=pick2_in p n e u y z zz f g h
    rcases List.mem_cons.mp mt with eq|mem
    · rw [eq,last_size];exact qe
    · exact two_pos p n up yp qp z zz f mem
  have ff:d.pay s (1-v.val) i+d.F j=(f:ℝ):=fee_sum c eta i.isLt v
  have gg:d.pay s (1-w.val) j+d.F k=(g:ℝ):=fee_sum c eta jl w
  have mag:d.secondMag s i v w z zz h ≤ height H:=by
    dsimp only [H];rcases h with ⟨idx,idxl⟩
    interval_cases idx
    · change alpha*p.len+alpha*n.len+height p.q.natAbs ≤ height (Mon.scale 0 n.len (firstMon p)).val.natAbs
      rw [mul_log 0 n.len (firstMon p) qp,first_log _ qp];push_cast;linarith
    · change alpha*n.len+((Window.jump p:ℝ)+X-(if z.val=0 then eta else 0)) ≤ height (Mon.scale 0 n.len (bigTerm p u z)).val.natAbs
      rw [mul_log 0 n.len (bigTerm p u z) (bundle_nz p up z (big_in ..))];push_cast
      linarith only [weighted_lower (z:=z.val) p up X eta h1 xu.1]
    · change d.pay s (1-v.val) i+d.F j+((Window.jump n:ℝ)+Y-(if zz.val=0 then eta else 0)) ≤ height (Mon.scale f 0 (bigTerm n y zz)).val.natAbs
      rw [ff,mul_log f 0 (bigTerm n y zz) (bundle_nz n yp zz (big_in ..))];push_cast
      linarith only [weighted_lower (z:=zz.val) n yp Y eta h1 yy.1]
    · change d.pay s (1-v.val) i+d.F j+(d.pay s (1-w.val) j+d.F k)+height e.q.natAbs ≤ height (lastMon (f+g) e).val.natAbs
      rw [ff,gg,last_log _ _ qe,Nat.cast_add]
  have raw:2^a*V^1000 < H^1000:=by
    apply reflects_price vp hp vc mag
    rw [period] at low;exact low
  have ef:f ≤ 4*a:=by have t:=toll_limit c i.isLt v;change f ≤ 2*b at t;omega
  have eg:g ≤ 4*a:=by have t:=toll_limit c jl w;change g ≤ 2*b at t;omega
  have long:6*a < 3^n.len:=by
    have en:e0 ≤ n.len:=by change (e0:ℝ) ≤ (n.len:ℝ) at guard;exact_mod_cast guard
    exact lg.trans_le ((Nat.pow_le_pow_right (by decide) en).trans (Nat.pow_le_pow_left (by decide) _))
  have yc:y.Coprime 3:=(c.end_coprime j jl w).of_dvd_right (by decide:3 ∣ 6)
  exact assemble_two up yp (c.end_coprime _ i.isLt v) yc sp sn se (c.four_terms _ i.isLt v vl)
    (c.adjacent_terms _ i.isLt v w vl wl) (c.upper2a mc jl vl) (c.upper2a mc kl wl) (c.upper_gap mc i.isLt)
    (c.upper_gap mc kl) (len_limit c i.isLt) (len_limit c jl) ((c.jump_cap i.isLt).trans bc)
    ((c.jump_cap jl).trans bc) ef eg long raw
end CollatzLib.CycleShape.FiveRuns.SixPrice.Actual
