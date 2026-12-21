import CollatzLib.OrderDescent
namespace CollatzLib.CycleShape.ThreeLap
open Collatz TurnSpread ValuationDistance CollatzLib.BasinWordBarrier

/-- At a run of identical odd exponents followed by a mismatched last
letter, the two affines have the same intercept. The initial signed
difference is a multiple of the total common halving clock including the
smaller final exponent. The quotient is an exact difference of weighted
next states after multiplication by the pure power of three. -/
theorem mismatch_quotient {w:List Nat}{x y u v X Y f r t:Nat}
    (px:Follows w x u)(py:Follows w y v)
    (endx:2^(f+r)*X=3*u+1)(endy:2^(f+t)*Y=3*v+1):
    ∃g:ℤ,(y:ℤ)-x=2^(clock w+f)*g ∧
      3^(w.length+1)*g=2^t*(Y:ℤ)-2^r*(X:ℤ):=by
  have hx:=word_affine px;have hy:=word_affine py
  have ax:(2:ℤ)^(clock w)*(u:ℤ)=3^w.length*(x:ℤ)+(TurnSpread.offset w:ℤ):=by exact_mod_cast hx
  have ay:(2:ℤ)^(clock w)*(v:ℤ)=3^w.length*(y:ℤ)+(TurnSpread.offset w:ℤ):=by exact_mod_cast hy
  have ex:(2:ℤ)^(f+r)*(X:ℤ)=3*(u:ℤ)+1:=by exact_mod_cast endx
  have ey:(2:ℤ)^(f+t)*(Y:ℤ)=3*(v:ℤ)+1:=by exact_mod_cast endy
  rw [pow_add] at ex ey
  have cross:(2:ℤ)^(clock w+f)*(2^t*(Y:ℤ)-2^r*(X:ℤ))=3^(w.length+1)*((y:ℤ)-x):=by
    rw [pow_add,pow_succ]
    linear_combination 2^(clock w)*(ey-ex)+3*(ay-ax)
  have cp:IsCoprime (2:ℤ) 3:=⟨-1,1,by norm_num⟩
  have cq:IsCoprime ((2:ℤ)^(clock w+f)) (3^(w.length+1)):= cp.pow_left.pow_right
  obtain ⟨g,ge⟩:=cq.dvd_of_dvd_mul_left ⟨_,cross.symm⟩
  refine ⟨g,ge,?_⟩
  rw [ge] at cross
  apply mul_left_cancel₀ (show (2:ℤ)^(clock w+f)≠0 by positivity)
  linear_combination -cross

/-- Both choices of the next state yield a usable three-term relation.
They share the same signed quotients; which choice is cheap may depend
on the cycle. -/
theorem either_endpoint {g g':ℤ}{B f r t X Y:Nat}
    (now:(3:ℤ)^B*g=2^t*(Y:ℤ)-2^r*(X:ℤ))
    (later:(Y:ℤ)-X=2^f*g'):
    (3:ℤ)^B*g=(2^t-2^r)*(X:ℤ)+2^(t+f)*g' ∧
    (3:ℤ)^B*g=(2^t-2^r)*(Y:ℤ)+2^(r+f)*g':=by
  constructor
  · rw [pow_add];linear_combination now + (2:ℤ)^t*later
  · rw [pow_add];linear_combination now + (2:ℤ)^r*later

/-- A proper pair has a nonzero quotient. At a mismatching last letter,
one normalized exponent zero and the other positive, it is odd. -/
theorem quotient_odd {g:ℤ}{B p X Y:Nat}(pp:0<p)(ox:X%2=1)(oy:Y%2=1)
    (rel:(3:ℤ)^B*g=2^p*(Y:ℤ)-X ∨ (3:ℤ)^B*g=(Y:ℤ)-2^p*(X:ℤ)):g%2=1:=by
  obtain ⟨q,rfl⟩:=Nat.exists_eq_succ_of_ne_zero pp.ne'
  have xx:(X:ℤ)%2=1:=by exact_mod_cast ox
  have yy:(Y:ℤ)%2=1:=by exact_mod_cast oy
  have p3:((3:ℤ)^B)%2=1:=by
    clear rel
    induction B with
    | zero=>decide
    | succ B ih=>rw [pow_succ,Int.mul_emod,ih];norm_num
  have lhs:((3:ℤ)^B*g)%2=g%2:=by
    rw [Int.mul_emod,p3,one_mul,Int.emod_emod]
  have ev (z:ℤ):((2:ℤ)^(q+1)*z)%2=0:=by
    rw [show (2:ℤ)^(q+1)*z=(2^q*z)*2 by rw [pow_succ];ring];simp
  rcases rel with u|u
  · replace lhs:=lhs.symm;rw [u,Int.sub_emod,ev,xx] at lhs;exact lhs
  · replace lhs:=lhs.symm;rw [u,Int.sub_emod,yy,ev] at lhs;exact lhs
end CollatzLib.CycleShape.ThreeLap
