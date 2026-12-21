import CollatzLib.SixApplyNodes
import CollatzLib.SixApplyRecord
namespace CollatzLib.CycleShape.FiveRuns.Window

theorem first_only_odd (p:Panel):(firstMon p).val.natAbs.Coprime 2:=by
  rw [Mon.abs_eq];simp only [firstMon,Mon.size,pow_zero,Nat.one_mul]
  exact ((by decide:Nat.Coprime 3 2).pow_left _).mul_left (panel_odd_quotient p)

theorem assemble_one {p n:Panel}{a u z f h:Nat}(up:0 < u)(uc:u.Coprime 6)(sp:p.q≠0)(sn:n.q≠0)
    (eq:(3:ℤ)^p.len*p.q-2^f*n.q-2^p.dy*(u:ℤ)+2^p.dx*(u:ℤ)=0)
    (ur:u ≤ 2^(2*a))(qp:p.q.natAbs ≤ 2^(2*a))(qn:n.q.natAbs ≤ 2^(2*a))
    (lp:p.len ≤ a)(jp:jump p ≤ 2*a)(fp:f ≤ 4*a)
    (cost:2^a*((lastMon f n).size*factors (oneBody p u z))^1000 < (pick1 p n u z f h).val.natAbs^1000):
    Nonempty (RawPaid a):=by
  have ap:=Int.natAbs_pos.mpr sp;have bp:=Int.natAbs_pos.mpr sn
  have lens:(oneBody p u z).length=(if z=0 then 1 else 2)+1:=by simp [oneBody,bundle_length]
  refine ⟨⟨lastMon f n,oneBody p u z,?_,?_,?_,whole_one_sum eq z,raw_one_clean sp sn up uc eq z,
    ⟨firstMon p,List.mem_cons_of_mem _ (first_in ..),first_only_odd p⟩,
    ⟨bigTerm p u z,List.mem_cons_of_mem _ (big_in_one ..),big_pure ..⟩,
    ⟨pick1 p n u z f h,pick1_in ..,cost⟩,?_⟩⟩
  · rw [lens];split <;> decide
  · rw [lens];split <;> decide
  · intro t mt;rcases List.mem_cons.mp mt with rfl|m
    · simpa using bp
    · exact one_pos p up ap z m
  · intro t mt;rcases List.mem_cons.mp mt with rfl|m
    · exact last_cap n (by omega) qn
    · exact (one_cap4 p ur qp lp jp z m).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem assemble_two {p n e:Panel}{a u v z w f g h:Nat}(up:0 < u)(vp:0 < v)(uc:u.Coprime 6)(vc:v.Coprime 3)
    (sp:p.q≠0)(sn:n.q≠0)(se:e.q≠0)
    (local1:(3:ℤ)^p.len*p.q-2^f*n.q-2^p.dy*(u:ℤ)+2^p.dx*(u:ℤ)=0)
    (eq:(3:ℤ)^(p.len+n.len)*p.q-2^(f+g)*e.q=3^n.len*((2^p.dy-2^p.dx)*(u:ℤ))+2^f*((2^n.dy-2^n.dx)*(v:ℤ)))
    (ur:u ≤ 2^(2*a))(vr:v ≤ 2^(2*a))(qp:p.q.natAbs ≤ 2^(2*a))(qe:e.q.natAbs ≤ 2^(2*a))
    (lp:p.len ≤ a)(ln:n.len ≤ a)(jp:jump p ≤ 2*a)(jn:jump n ≤ 2*a)(fp:f ≤ 4*a)(gp:g ≤ 4*a)
    (long:6*a < 3^n.len)
    (cost:2^a*((lastMon (f+g) e).size*factors (twoBody p n u v z w f))^1000 < (pick2 p n e u v z w f g h).val.natAbs^1000):
    Nonempty (RawPaid a):=by
  have ap:=Int.natAbs_pos.mpr sp;have ep:=Int.natAbs_pos.mpr se
  have ln2:(twoBody p n u v z w f).length=(if w=0 then 1 else 2)+((if z=0 then 1 else 2)+1):=by simp [twoBody,oneBody,bundle_length]
  have pc:(Mon.scale f 0 (bigTerm n v w)).th=0:=by simp [Mon.scale,big_pure]
  have xn:=two_clean (raw_one_clean sp sn up uc local1 z) vc jn long w (f:=f)
  refine ⟨⟨lastMon (f+g) e,twoBody p n u v z w f,?_,?_,?_,whole_two_sum eq z w,xn,
    ⟨_,pick2_in p n e u v z w f g 0,raw_first_coprime p 0 n.len⟩,
    ⟨_,pick2_in p n e u v z w f g 2,pc⟩,
    ⟨pick2 p n e u v z w f g h,pick2_in ..,cost⟩,?_⟩⟩
  · rw [ln2];split_ifs <;> decide
  · rw [ln2];split_ifs <;> decide
  · intro t mt;rcases List.mem_cons.mp mt with rfl|m
    · simpa using ep
    · exact two_pos p n up vp ap z w f m
  · intro t mt;rcases List.mem_cons.mp mt with rfl|m
    · exact last_cap e (by omega) qe
    · exact (two_cap8 p n ur vr qp lp ln jp jn z w f fp m).trans (Nat.pow_le_pow_right (by decide) (by omega))
end CollatzLib.CycleShape.FiveRuns.Window
