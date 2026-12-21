import CollatzLib.SixApplyPrices
import CollatzLib.SixApplyClean
namespace CollatzLib.CycleShape.FiveRuns.Window
open Collatz
@[simp] theorem factors_add (xs ys:List Mon):factors (xs++ys)=factors xs*factors ys:=by simp [factors,List.prod_append]
@[simp] theorem values_add (xs ys:List Mon):values (xs++ys)=values xs++values ys:=List.map_append ..
@[simp] theorem last_size (f:Nat)(p:Panel):(lastMon f p).size=p.q.natAbs:=by simp [lastMon,Mon.size]
@[simp] theorem first_size (p:Panel):(⟨0,p.len,p.q⟩:Mon).size=p.q.natAbs:=rfl
@[simp] theorem one_factors (p:Panel)(u z:Nat):factors (oneBody p u z)=feeBundle p u z*p.q.natAbs:=by
  rw [oneBody,factors_add,bundle_factors];simp [factors,Mon.size]
@[simp] theorem two_factors (p n:Panel)(u v z w f:Nat):
    factors (twoBody p n u v z w f)=feeBundle n v w*(feeBundle p u z*p.q.natAbs):=by
  rw [twoBody,factors_add,scale_factors,scale_factors,bundle_factors,one_factors]
noncomputable def price (p:Panel)(V h:ℝ)(z:Nat):ℝ:=if z=0 then (jump p:ℝ)+V+h else 2*(V+h)
noncomputable def proxy (p:Panel)(V h:ℝ)(z:Nat):ℝ:=(jump p:ℝ)+V-(if z=0 then h else 0)

theorem cost_one (p n:Panel)(f:Nat){u z:Nat}(up:0 < u)(qp:0 < p.q.natAbs)(qn:0 < n.q.natAbs)
    (V h:ℝ)(ub:height u ≤ V+h):
    height ((lastMon f n).size*factors (oneBody p u z)) ≤ height p.q.natAbs+height n.q.natAbs+price p V h z:=by
  have pos:=short_fold (z:=z) p up
  rw [last_size,one_factors,height_mul qn (Nat.mul_pos pos qp),height_mul pos qp]
  have q:=price_head (z:=z) p up V h ub;dsimp only [price];linarith

theorem cost_two (p n e:Panel)(f g:Nat){u v z w:Nat}(up:0 < u)(vp:0 < v)
    (qp:0 < p.q.natAbs)(qe:0 < e.q.natAbs)(X Y h:ℝ)(ub:height u ≤ X+h)(vb:height v ≤ Y+h):
    height ((lastMon (f+g) e).size*factors (twoBody p n u v z w f)) ≤
      height p.q.natAbs+height e.q.natAbs+price p X h z+price n Y h w:=by
  have pos:=short_fold (z:=z) p up;have pos':=short_fold (z:=w) n vp
  rw [last_size,two_factors,height_mul qe (Nat.mul_pos pos' (Nat.mul_pos pos qp)),
    height_mul pos' (Nat.mul_pos pos qp),height_mul pos qp]
  have a:=price_head (z:=z) p up X h ub;have b:=price_head (z:=w) n vp Y h vb;dsimp only [price];linarith

theorem mono_pos {t:Mon}(tp:0 < t.size):0 < t.val.natAbs:=by
  rw [Mon.abs_eq];exact Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))) tp

theorem one_pos (p:Panel){u:Nat}(up:0 < u)(qp:0 < p.q.natAbs)(z:Nat){t:Mon}(m:t∈oneBody p u z):0 < t.size:=by
  rw [oneBody,List.mem_append] at m;rcases m with h|h
  · exact bundle_nz p up z h
  · simp only [List.mem_singleton] at h;subst t;exact qp

theorem two_pos (p n:Panel){u v:Nat}(up:0 < u)(vp:0 < v)(qp:0 < p.q.natAbs)(z w f:Nat){t:Mon}
    (m:t∈twoBody p n u v z w f):0 < t.size:=by
  rw [twoBody,List.mem_append] at m;rcases m with h|h
  · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp h;change 0 < r.size;exact bundle_nz n vp w hr
  · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp h;change 0 < r.size;exact one_pos p up qp z hr

theorem two_power3 (l:Nat):(3:Nat)^l ≤ 2^(2*l):=by
  rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
theorem pay_mul {x y a b:Nat}(h:x ≤ 2^a)(q:y ≤ 2^b):x*y ≤ 2^(a+b):=by rw [pow_add];exact Nat.mul_le_mul h q

theorem one_cap4 (p:Panel){u a:Nat}(up:u ≤ 2^(2*a))(qp:p.q.natAbs ≤ 2^(2*a))
    (lp:p.len ≤ a)(jp:jump p ≤ 2*a)(z:Nat){v:Mon}(mv:v∈oneBody p u z):v.val.natAbs ≤ 2^(4*a):=by
  rw [oneBody,List.mem_append] at mv
  have ec:2*a+2*a=4*a:=by omega
  rcases mv with h|h
  · apply (residual_cap p u z h).trans
    exact ec ▸ pay_mul (Nat.pow_le_pow_right (by decide) jp) up
  · simp only [List.mem_singleton] at h;subst v
    have lo:3^p.len ≤ (2:Nat)^(2*a):=(two_power3 p.len).trans (Nat.pow_le_pow_right (by decide) (by omega))
    simpa [Mon.abs_eq,Mon.size,ec] using pay_mul lo qp

theorem two_cap8 (p n:Panel){u v a:Nat}(up:u ≤ 2^(2*a))(vp:v ≤ 2^(2*a))(qp:p.q.natAbs ≤ 2^(2*a))
    (lp:p.len ≤ a)(ln:n.len ≤ a)(jp:jump p ≤ 2*a)(jn:jump n ≤ 2*a)(z w f:Nat)(fp:f ≤ 4*a){t:Mon}
    (mt:t∈twoBody p n u v z w f):t.val.natAbs ≤ 2^(8*a):=by
  rw [twoBody,List.mem_append] at mt
  rcases mt with m|m
  · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp m
    have rc:r.val.natAbs ≤ 2^(4*a):=(residual_cap n v w hr).trans (by simpa [show 2*a+2*a=4*a by omega] using pay_mul (Nat.pow_le_pow_right (by decide) jn) vp)
    have raw:=pay_mul (Nat.pow_le_pow_right (by decide:0 < 2) fp) rc
    simpa [Mon.scale_val,Int.natAbs_mul,Int.natAbs_pow,show 4*a+4*a=8*a by omega] using raw
  · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp m
    have rc:=one_cap4 p up qp lp jp z hr
    have lo:3^n.len ≤ (2:Nat)^(4*a):=(two_power3 n.len).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have raw:=pay_mul lo rc
    simpa [Mon.scale_val,Int.natAbs_mul,Int.natAbs_pow,show 4*a+4*a=8*a by omega] using raw
end CollatzLib.CycleShape.FiveRuns.Window
