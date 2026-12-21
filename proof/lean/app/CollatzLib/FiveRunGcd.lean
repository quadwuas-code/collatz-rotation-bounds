import CollatzLib.FiveRunSizes
namespace CollatzLib.CycleShape.FiveRuns
/-- Normalize a four-term equation by the gcd of the two quotients and
the common endpoint *before* multiplying by powers of two and three.
Coprimality of that endpoint to six makes this the true content. -/
def content (g h u:Nat):Nat:=(g.gcd h).gcd u

theorem primitive_base (g h u:Nat)(up:0 < u):
    let d:=content g h u
    0 < d ∧ d∣g ∧ d∣h ∧ d∣u ∧ ((g/d).gcd (h/d)).gcd (u/d)=1:=by
  let d:=content g h u
  have du:d∣u:=Nat.gcd_dvd_right _ _
  have dp:0 < d:=Nat.gcd_pos_of_pos_right _ up
  have dc:d∣g.gcd h:=Nat.gcd_dvd_left _ _
  have dg:d∣g:=dc.trans (Nat.gcd_dvd_left ..)
  have dh:d∣h:=dc.trans (Nat.gcd_dvd_right ..)
  refine ⟨dp,dg,dh,du,?_⟩
  change ((g/d).gcd (h/d)).gcd (u/d)=1
  apply Nat.eq_of_mul_eq_mul_left dp
  calc d*((g/d).gcd (h/d)).gcd (u/d)=(d*((g/d).gcd (h/d))).gcd (d*(u/d)):=by simp only [Nat.gcd_mul_left]
       _=((d*(g/d)).gcd (d*(h/d))).gcd (d*(u/d)):=by simp only [Nat.gcd_mul_left]
       _=(g.gcd h).gcd u:=by rw [Nat.mul_div_cancel' dg,Nat.mul_div_cancel' dh,Nat.mul_div_cancel' du]
       _=d*1:=by simp [d,content]

theorem prime_content {g h u i j k:Nat}(up:0 < u)(cop:u.Coprime 6):
    (((3^i*g).gcd (2^j*h)).gcd u).gcd (2^k*u)=content g h u:=by
  have cu2:u.Coprime 2:=cop.of_dvd_right (by decide:2∣6)
  have cu3:u.Coprime 3:=cop.of_dvd_right (by decide:3∣6)
  let D:=((3^i*g).gcd (2^j*h)).gcd u
  have du:D∣u:=Nat.gcd_dvd_right _ _
  have dc:D∣(3^i*g).gcd (2^j*h):=Nat.gcd_dvd_left _ _
  have lb:content g h u∣D:=by
    obtain ⟨_,cg,ch,cu,_⟩:=primitive_base g h u up
    exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_mul_of_dvd_right cg _) (dvd_mul_of_dvd_right ch _)) cu
  have cd2:D.Coprime (2^j):=(cu2.of_dvd_left du).pow_right _
  have cd3:D.Coprime (3^i):=(cu3.of_dvd_left du).pow_right _
  have dg:D∣g:=cd3.dvd_of_dvd_mul_left (dc.trans (Nat.gcd_dvd_left ..))
  have dh:D∣h:=cd2.dvd_of_dvd_mul_left (dc.trans (Nat.gcd_dvd_right ..))
  have ub:D∣content g h u:=Nat.dvd_gcd (Nat.dvd_gcd dg dh) du
  change D.gcd (2^k*u)=_
  rw [Nat.gcd_eq_left (dvd_mul_of_dvd_right du _)]
  exact Nat.dvd_antisymm ub lb

theorem max_scale (d x y:Nat):max (d*x) (d*y)=d*max x y:=by
  rcases le_total x y with h|h
  · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_left _ h)]
  · rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_left _ h)]

theorem saving_divide {d v H a:Nat}(dp:0 < d)(rp:0 < H)
    (save:2^a*(d^4*v)^1000 < (d*H)^1000):2^a*v^1000 < H^1000:=by
  have d1:1 ≤ d:=dp
  have lo:d ≤ d^4:=by calc d=d^1:=by simp
                          _ ≤ _:=Nat.pow_le_pow_right dp (by decide)
  have up:=Nat.pow_le_pow_left lo 1000
  rw [mul_pow,mul_pow] at save
  apply (Nat.mul_lt_mul_left (Nat.pow_pos dp (n:=1000))).mp
  calc d^1000*(2^a*v^1000) ≤ (d^4)^1000*(2^a*v^1000):=Nat.mul_le_mul_right _ up
       _=2^a*((d^4)^1000*v^1000):=by ring
       _ < d^1000*H^1000:=save

/-- The exact Evertse-parameter transition for a normalized primitive
tuple: saving one part per thousand of the period and a height ceiling of
ten times its bitlength give a fixed positive exponent gap. -/
theorem effective_height_gap {a v H:Nat}(vp:0 < v)(save:2^a*v^1000 < H^1000)
    (cap:H ≤ 2^(10*a)):2^a < H^1000 ∧ v^10000 < H^9999:=by
  have one:1 ≤ v^1000:=Nat.pow_pos vp
  have hpos:0 < H:=by by_contra! bad;interval_cases H;simp at save
  constructor
  · calc 2^a ≤ 2^a*v^1000:=by simpa using Nat.mul_le_mul_left (2^a) one
         _ < H^1000:=save
  · have dec:(2^a*v^1000)^10 < (H^1000)^10:=Nat.pow_lt_pow_left save (by decide)
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at dec
    have ca:H ≤ 2^(a*10):=by simpa only [Nat.mul_comm] using cap
    apply (Nat.mul_lt_mul_left hpos).mp
    calc H*v^10000 ≤ 2^(a*10)*v^10000:=Nat.mul_le_mul_right _ ca
         _ < H^10000:=dec
         _=H*H^9999:=by rw [show 10000=9999+1 by decide,pow_succ];ring
end CollatzLib.CycleShape.FiveRuns
