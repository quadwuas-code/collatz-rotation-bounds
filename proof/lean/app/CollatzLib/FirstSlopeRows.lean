import CollatzLib.FirstSlopeEnvelope
import CollatzLib.PowerWindows
namespace CollatzLib.CycleShape.TurnSpread
open Packed
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

/-- Smaller denominators between Farey neighbors of a designated fraction
can only be copies of that fraction, from both open sides. -/
theorem isolate {s b p q A B u v:Nat}(ap:0< A)(det1:B*q=p*A+1)(det2:u*A=B*v+1)
    (gap1:p*s< q*b)(gap2:v*b< u*s)(short1:s< q+A)(short2:s< A+v):
    ∃g,s=g*A ∧ b=g*B:=by
  have e:A*b=B*s:=by
    rcases lt_trichotomy (A*b) (B*s) with lt|e|gt
    · obtain ⟨ip,jp,h,_⟩:=farey_positive_coordinates gap1 lt det1
      have l:=Nat.mul_le_mul_left q ip;have r:=Nat.mul_le_mul_left A jp
      simp only [Nat.mul_one] at l r
      omega
    · exact e
    · obtain ⟨ip,jp,h,_⟩:=farey_positive_coordinates gt gap2 det2
      have l:=Nat.mul_le_mul_left A ip;have r:=Nat.mul_le_mul_left v jp
      simp only [Nat.mul_one] at l r;omega
  let g:=q*b-p*s
  have val:g+p*s=q*b:=Nat.sub_add_cancel gap1.le
  have ee:=congrArg (·*s) det1
  have v1:=congrArg (A*·) val
  have v2:=congrArg (q*·) e
  have gg:s=g*A:=by nlinarith only [ee,v1,v2]
  refine ⟨g,gg,?_⟩
  apply Nat.mul_left_cancel ap
  rw [e,gg];ring

/-- Scaled window-to-window comparison; proofs need only tiny bounded
mantissas and the exponent difference, not two million-bit direct powers. -/
theorem scaled_window_lt {X Y n F ex Lx Ux ey Ly Uy k d:Nat}(fp:0< F)
    (wx:PowerWindow X n F ex Lx Ux)(wy:PowerWindow Y n F ey Ly Uy)
    (align:ex+d=k+ey)(mant:Ux< Ly*2^d):X^n<2^k*Y^n:=by
  apply (Nat.mul_lt_mul_right fp).mp
  calc
    X^n*F≤ Ux*2^ex:=wx.hi
    _ < (Ly*2^d)*2^ex:=Nat.mul_lt_mul_of_pos_right mant (Nat.two_pow_pos _)
    _=2^k*(Ly*2^ey):=by
      calc
        _=Ly*2^(ex+d):=by rw [Nat.pow_add];ring
        _=_:=by rw [align,Nat.pow_add];ring
    _≤2^k*(Y^n*F):=Nat.mul_le_mul_left _ wy.lo
    _=_:=by ring

theorem no_bad_specific {m A B g M:Nat}(odd:m%2=1)(ap:0< A)(cop:A.Coprime B)
    (slope:3^A≤2^B)(root:(100*A)^A≤2*(100*A-69)^A)(fit:69≤100*A)
    (sz:M≤ m)(ge:3^(g*A)≤2^(g*B))
    (bad:2^(g*B)*g*(100*A)<414*M*(2^(g*B)-3^(g*A)))
    (clock_eq:hopTime (g*A) m=g*B)(no:∀j< g*A,2^hopTime j m≤3^j):
    hopIter (g*A) m< m:=by
  by_contra! stall
  have fee:=first_reduced_fee odd ap cop slope (Nat.sub_add_cancel fit) root
    (by omega:0<100*A) clock_eq no
  have lo:=Nat.mul_le_mul_left (414*2^(g*B)) stall
  have hi:=Nat.mul_le_mul_left (414*(2^(g*B)-3^(g*A))) sz
  have addp:=Nat.sub_add_cancel ge
  nlinarith only [fee,lo,hi,bad,congrArg (fun z=>414*m*z) addp]
theorem first_bracket {m s M X p q u v:Nat}(odd:m%2=1)(sp:0< s)(floor_:M≤ m)
    (early:∀j< s,2^hopTime j m≤3^j)(contract:3^s<2^hopTime s m)(stall:m≤ hopIter s m)
    (qp:0< q)(base:3*M+1=X)(lo:2^p≤3^q)(hi:X^v<2^u*M^v):
    p*s< q*hopTime s m ∧ v*hopTime s m< u*s:=by
  have up:=first_cone odd sp floor_ early stall
  rw [base] at up
  exact affine_open_bracket qp sp contract up lo hi

theorem root_cast {A D R:Nat}(d:100*A=D)(r:100*A-69=R)(h:D^A<2^1*R^A):
    (100*A)^A≤2*(100*A-69)^A:=by rw [d] at r ⊢;rw [r];simpa only [Nat.pow_one] using h.le
end CollatzLib.CycleShape.TurnSpread
