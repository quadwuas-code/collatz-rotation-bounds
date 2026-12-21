import CollatzLib.FiveRunSizes
namespace CollatzLib.CycleShape.FiveRuns.Window
/-- Elementary lifting specifically for the ratio of the two power-of-two
terminal residuals in a positive Collatz block. -/
theorem special_cube (h:Nat):∃k:ℤ,(4:ℤ)^((3:Nat)^h)=1+3*(3:ℤ)^h*(1+3*k):=by
  induction h with
  | zero=>exact ⟨0,by norm_num⟩
  | succ h ih=>
    obtain ⟨k,eq⟩:=ih
    let q:=1+3*k;let r:ℤ:=3^h
    refine ⟨k+r*q^2+r^2*q^3,?_⟩
    rw [Nat.pow_succ,pow_mul,eq,pow_succ];dsimp only [q,r];ring

theorem first_order_power (r q:ℤ)(u:Nat):∃k:ℤ,(1+3*r*q)^u=1+3*r*((u:ℤ)*q+3*k):=by
  induction u with
  | zero=>exact ⟨0,by norm_num⟩
  | succ u ih=>
    obtain ⟨k,eq⟩:=ih
    refine ⟨k+r*((u:ℤ)*q+3*k)*q,?_⟩
    rw [pow_succ,eq];push_cast;ring

theorem even_if_three {d:Nat}(eq:(3:ℤ)∣2^d-1):2∣d:=by
  by_contra no
  have odd:d=2*(d/2)+1:=by omega
  let u:=d/2
  have a:(3:ℤ)∣4^u-1:=by
    obtain ⟨k,h⟩:=first_order_power 1 1 u
    change (4:ℤ)^u=1+3*1*((u:ℤ)*1+3*k) at h
    exact ⟨(u:ℤ)+3*k,by rw [h];ring⟩
  obtain ⟨k,di⟩:=eq
  obtain ⟨w,wi⟩:=a
  have ed:d=2*u+1:=odd
  rw [ed,pow_succ,pow_mul] at di
  change (4:ℤ)^u*2-1=3*k at di;omega

/-- The terminal residual cannot vanish mod 3^L unless its valuation
jump costs at least 2*3^(L−1) halves. -/
theorem jump_divisor {d:Nat}(h:Nat)(eq:(3:ℤ)^(h+1)∣2^d-1):2*(3:Nat)^h∣d:=by
  induction h with
  | zero=>simp only [pow_zero,mul_one];apply even_if_three;simpa using eq
  | succ h ih=>
    have smaller:(3:ℤ)^(h+1)∣2^d-1:=(pow_dvd_pow 3 (Nat.le_succ _)).trans eq
    obtain ⟨u,ed⟩:=ih smaller
    obtain ⟨k,pk⟩:=special_cube h
    let r:ℤ:=3^h;let q:ℤ:=1+3*k
    obtain ⟨v,pu⟩:=first_order_power r q u
    obtain ⟨z,div⟩:=eq
    have val:(2:ℤ)^d=(1+3*r*q)^u:=by rw [ed,pow_mul,pow_mul];change ((4:ℤ)^((3:Nat)^h))^u=_;rw [pk]
    rw [val,pu,pow_succ,pow_succ] at div
    have exactEq:(3*r)*((u:ℤ)*q+3*v)=(3*r)*(3*z):=by dsimp only [r] at div ⊢;linear_combination div
    have nz:3*r≠0:=by dsimp only [r];positivity
    have d3:(3:ℤ)∣(u:ℤ):=by
      have sm:=mul_left_cancel₀ nz exactEq
      refine ⟨z-v-(u:ℤ)*k,?_⟩
      dsimp only [q] at sm;linear_combination sm
    have dv:3∣u:=by exact_mod_cast d3
    obtain ⟨w,uw⟩:=dv
    refine ⟨w,?_⟩;rw [ed,uw,pow_succ];ring

theorem admissible {a d L:Nat}(lp:0 < L)(dp:0 < d)(cap:d ≤ 2*a)(large:6*a < (3:Nat)^L):
    ¬(3:ℤ)^L∣2^d-1:=by
  intro eq
  obtain ⟨h,lh⟩:=Nat.exists_eq_succ_of_ne_zero lp.ne'
  rw [lh] at eq large
  have le:=Nat.le_of_dvd dp (jump_divisor h eq)
  rw [pow_succ] at large;omega
end CollatzLib.CycleShape.FiveRuns.Window
