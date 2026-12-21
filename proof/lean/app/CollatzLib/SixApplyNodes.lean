import CollatzLib.SixApplyCost
namespace CollatzLib.CycleShape.FiveRuns.Window
open Collatz RankRate
noncomputable def firstMon (p:Panel):Mon:=⟨0,p.len,p.q⟩
noncomputable def pick1 (p n:Panel)(u z f:Nat):Nat→Mon
| 0=>firstMon p
| 1=>lastMon f n
| _=>bigTerm p u z
noncomputable def pick2 (p n e:Panel)(u v z w f g:Nat):Nat→Mon
| 0=>Mon.scale 0 n.len (firstMon p)
| 1=>Mon.scale 0 n.len (bigTerm p u z)
| 2=>Mon.scale f 0 (bigTerm n v w)
| _=>lastMon (f+g) e

theorem first_in (p:Panel)(u z:Nat):firstMon p∈oneBody p u z:=by simp [oneBody,firstMon]
theorem big_in_one (p:Panel)(u z:Nat):bigTerm p u z∈oneBody p u z:=List.mem_append_left _ (big_in ..)
theorem pick1_in (p n:Panel)(u z f h:Nat):pick1 p n u z f h∈(lastMon f n)::oneBody p u z:=by
  rcases h with (_|_|h)
  · exact List.mem_cons_of_mem _ (first_in ..)
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (big_in_one ..)
theorem pick2_in (p n e:Panel)(u v z w f g h:Nat):pick2 p n e u v z w f g h∈lastMon (f+g) e::twoBody p n u v z w f:=by
  rcases h with (_|_|_|h)
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem (first_in ..)))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem (big_in_one ..)))
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (big_in ..)))
  · exact List.mem_cons_self ..

theorem first_log (p:Panel)(pos:0 < p.q.natAbs):
    height (firstMon p).val.natAbs=alpha*p.len+height p.q.natAbs:=by simpa [firstMon,Mon.size] using Mon.height_val (firstMon p) pos
theorem last_log (p:Panel)(f:Nat)(pos:0 < p.q.natAbs):
    height (lastMon f p).val.natAbs=f+height p.q.natAbs:=by
  have h:=Mon.height_val (lastMon f p) (last_size f p ▸ pos)
  simpa [lastMon,Mon.size] using h
theorem mul_log (u v:Nat)(r:Mon)(pos:0 < r.size):
    height (Mon.scale u v r).val.natAbs=u+alpha*v+height r.val.natAbs:=by
  rw [Mon.height_val _ (show 0 < (Mon.scale u v r).size from pos),Mon.height_val _ pos]
  simp only [Mon.scale,Mon.size,Nat.cast_add];ring

theorem last_cap (p:Panel){f a:Nat}(fp:f ≤ 8*a)(qp:p.q.natAbs ≤ 2^(2*a)):
    (lastMon f p).val.natAbs ≤ 2^(10*a):=by
  simpa [Mon.abs_eq,lastMon,Mon.size,show 8*a+2*a=10*a by omega] using pay_mul (Nat.pow_le_pow_right (by decide) fp) qp

theorem whole_one_sum {p n:Panel}{u f:Nat}
    (eq:(3:ℤ)^p.len*p.q-2^f*n.q-2^p.dy*(u:ℤ)+2^p.dx*(u:ℤ)=0)(z:Nat):
    (lastMon f n).val+(values (oneBody p u z)).sum=0:=by
  rw [oneBody,values_add,List.sum_append,bundle_sum]
  simp [lastMon,values,Mon.val];linear_combination eq

theorem whole_two_sum {p n e:Panel}{u v f g:Nat}
    (eq:(3:ℤ)^(p.len+n.len)*p.q-2^(f+g)*e.q=
      3^n.len*((2^p.dy-2^p.dx)*(u:ℤ))+2^f*((2^n.dy-2^n.dx)*(v:ℤ)))(z w:Nat):
    (lastMon (f+g) e).val+(values (twoBody p n u v z w f)).sum=0:=by
  rw [twoBody,values_add,List.sum_append,scale_values,scale_values,sum_scaled,sum_scaled,bundle_sum,
    oneBody,values_add,List.sum_append,bundle_sum]
  simp [values,Mon.val,lastMon,pow_add] at eq ⊢;linear_combination eq

theorem raw_first_coprime (p:Panel)(u v:Nat):
    ((Mon.scale 0 v (firstMon p)).val).natAbs.Coprime 2:=by
  simp only [Mon.abs_eq,Mon.scale,firstMon,Mon.size,Nat.zero_add,pow_zero,Nat.one_mul]
  exact ((by decide:Nat.Coprime 3 2).pow_left _).mul_left (panel_odd_quotient p)
end CollatzLib.CycleShape.FiveRuns.Window
