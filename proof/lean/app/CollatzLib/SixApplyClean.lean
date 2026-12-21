import CollatzLib.SixApplyBundle
import CollatzLib.WindowGuard
namespace CollatzLib.CycleShape.FiveRuns.Window
open Collatz Circuit
noncomputable def negEnd (p:Panel)(u:ℤ):ℤ:= -(2^p.dy*u)
noncomputable def posEnd (p:Panel)(u:ℤ):ℤ:=2^p.dx*u
noncomputable def pairList (x y:ℤ)(z:Nat):List ℤ:=if z=0 then [x+y] else [x,y]
noncomputable def oneBody (p:Panel)(u z:Nat):List Mon:=bundle p.dx p.dy u z++[⟨0,p.len,p.q⟩]
noncomputable def lastMon (e:Nat)(p:Panel):Mon:=⟨e,0,-p.q⟩
noncomputable def twoBody (p n:Panel)(u v z vfold f:Nat):List Mon:=
    (bundle n.dx n.dy v vfold).map (Mon.scale f 0)++(oneBody p u z).map (Mon.scale 0 n.len)

theorem values_bundle (p:Panel)(u z:Nat):values (bundle p.dx p.dy u z)=pairList (negEnd p u) (posEnd p u) z:=by
  by_cases h:z=0 <;> simp [values,bundle,pairList,h,negEnd,posEnd,Mon.val] <;> ring
theorem list_change {x y:ℤ}{l:List ℤ}(hp:Clean (x::y::l))(spl:Nat):Clean (pairList x y spl++l):=by
  by_cases z:spl=0
  · simpa [pairList,z] using folded_clean hp
  · simpa [pairList,z] using hp
theorem one_values (p:Panel)(u z:Nat):
    values (oneBody p u z)=pairList (negEnd p u) (posEnd p u) z++[(3:ℤ)^p.len*p.q]:=by
  unfold oneBody;rw [show values (bundle p.dx p.dy u z++[⟨0,p.len,p.q⟩])=
    values (bundle p.dx p.dy u z)++values [⟨0,p.len,p.q⟩] from List.map_append ..,values_bundle]
  simp [values,Mon.val]

theorem raw_one_clean {p n:Panel}{u f:Nat}(sp:p.q≠0)(np:n.q≠0)(up:0 < u)(uc:u.Coprime 6)
    (eq:(3:ℤ)^p.len*p.q-2^f*n.q-2^p.dy*(u:ℤ)+2^p.dx*(u:ℤ)=0)(z:Nat):
    Clean (values (oneBody p u z)):=by
  let A:ℤ:=3^p.len*p.q;let B:ℤ:=2^f*n.q
  have bne:B≠0:=mul_ne_zero (by positivity) np
  have ane:A≠0:=mul_ne_zero (by positivity) sp
  have ad:(3:ℤ)∣A:=dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero p.pre)) _
  have no (d:Nat):¬(3:ℤ)∣2^d*(u:ℤ):=by
    have h:=Circuit.end_mod3 uc d;exact_mod_cast h
  have e3:¬(3:ℤ)∣negEnd p u:=by simpa [negEnd] using no p.dy
  have f3:¬(3:ℤ)∣posEnd p u:=no p.dx
  have ef:negEnd p u+posEnd p u≠0:=by
    have hi:0 < ((2:ℤ)^p.dx-2^p.dy).natAbs:=by rw [diff_abs];have h:=Nat.one_lt_pow (jump_pos p).ne' (by decide:1 < 2);omega
    rw [show negEnd p u+posEnd p u=(2^p.dx-2^p.dy)*(u:ℤ) by dsimp only [negEnd,posEnd];ring]
    exact mul_ne_zero (Int.natAbs_pos.mp hi) (by exact_mod_cast up.ne')
  have all:A+negEnd p u+posEnd p u=B:=by dsimp only [A,B,negEnd,posEnd];linear_combination eq
  rw [one_values];exact list_change (initial_three all bne ane ad e3 f3 ef) z

theorem terminal_guard (p:Panel){q a:Nat}(cop:q.Coprime 3)(cap:jump p≤2*a)(large:6*a < (3:Nat)^p.len):
    ¬(3:ℤ)^p.len∣negEnd p q ∧ ¬(3:ℤ)^p.len∣posEnd p q ∧ ¬(3:ℤ)^p.len∣negEnd p q+posEnd p q:=by
  have lp:0 < p.len:=Nat.succ_pos _
  have gg:=guard_factors lp (jump_pos p) cop (admissible lp (jump_pos p) cap large)
  obtain ⟨one,two,three⟩:=gg
  rcases p.extras with ⟨dx,dy⟩|⟨dx,dy⟩
  · simp only [negEnd,posEnd,dx,pow_zero,one_mul,neg_add_eq_sub] at ⊢
    simpa only [jump,dx,Nat.zero_add] using And.intro two (And.intro one three)
  · have n:¬(3:ℤ)^p.len∣-(q:ℤ):=by simpa using one
    have t:¬(3:ℤ)^p.len∣2^p.dx*(q:ℤ):=by simpa [jump,dy] using two
    have tt:¬(3:ℤ)^p.len∣(-(q:ℤ))+2^p.dx*(q:ℤ):=by
      intro dv;apply three;rw [jump,dy,Nat.add_zero];have zz:=dvd_neg.mpr dv
      convert zz using 1 <;> ring
    simpa only [negEnd,posEnd,dy,pow_zero,one_mul] using And.intro n (And.intro t tt)

theorem two_clean {p n:Panel}{u v z f a:Nat}(hp:Clean (values (oneBody p u z)))
    (cop:v.Coprime 3)(cap:jump n≤2*a)(large:6*a < (3:Nat)^n.len)(fold:Nat):
    Clean (values (twoBody p n u v z fold f)):=by
  let Q:Nat:=2^f*v
  have cq:Q.Coprime 3:=((by decide:Nat.Coprime 2 3).pow_left f).mul_left cop
  obtain ⟨ne,nf,nx⟩:=terminal_guard n cq cap large
  have raw:=glue hp (by positivity:(3:ℤ)^n.len≠0) ne nf nx
  have good:=list_change raw fold
  have e:values ((bundle n.dx n.dy v fold).map (Mon.scale f 0))=pairList (negEnd n Q) (posEnd n Q) fold:=by
    rw [scale_values,values_bundle];by_cases h:fold=0 <;>
      simp [Q,pairList,h,negEnd,posEnd] <;> ring_nf <;> simp
  unfold twoBody
  rw [show ∀xs ys:List Mon,values (xs++ys)=values xs++values ys from fun xs ys=>List.map_append ..]
  rw [e,scale_values];simpa using good
end CollatzLib.CycleShape.FiveRuns.Window
