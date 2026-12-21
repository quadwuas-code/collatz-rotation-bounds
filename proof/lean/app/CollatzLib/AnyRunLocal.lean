import CollatzLib.AnyRunIdentity
import CollatzLib.WindowGuard
namespace CollatzLib.CycleShape.FiveRuns
open Collatz Circuit
namespace Necklace
variable {s a b m:Nat}
theorem join_two {L M F G:Nat}{q r t X Y:ℤ}
    (one:3^L*q-2^F*r=X)(two:3^M*r-2^G*t=Y):
    3^(L+M)*q-2^(F+G)*t=3^M*X+2^F*Y:=by
  rw [pow_add,pow_add];linear_combination (3:ℤ)^M*one+(2:ℤ)^F*two

/-- Exactly two adjacent panels, any mismatch count, either endpoint at
each cut. The middle trajectory quotient is absent from the result. -/
theorem adjacent_terms (c:Necklace s a b m)(i:Nat)(ih:i < s)(v w:Nat)(v2:v ≤ 1)(w2:w ≤ 1):
    let j:=(i+1)%s;let k:=(j+1)%s
    let p:=c.pane i;let n:=c.pane j;let e:=c.pane k
    let f:=extra p (1-v)+n.fee;let g:=extra n (1-w)+e.fee
    (3:ℤ)^(p.len+n.len)*p.q-2^(f+g)*e.q=
      3^n.len*((2^p.dy-2^p.dx)*(start n v:ℤ))+
      2^f*((2^n.dy-2^n.dx)*(start e w:ℤ)):=by
  let j:=(i+1)%s;let k:=(j+1)%s
  let p:=c.pane i;let n:=c.pane j;let e:=c.pane k
  let f:=extra p (1-v)+n.fee;let g:=extra n (1-w)+e.fee
  have sp:0 < s:=by omega
  have jh:j < s:=Nat.mod_lt _ sp
  have one:=c.four_terms i ih v v2
  have two:=c.four_terms j jh w w2
  change (3:ℤ)^p.len*p.q-2^f*n.q-2^p.dy*(start n v:ℤ)+2^p.dx*(start n v:ℤ)=0 at one
  change (3:ℤ)^n.len*n.q-2^g*e.q-2^n.dy*(start e w:ℤ)+2^n.dx*(start e w:ℤ)=0 at two
  apply join_two (r:=n.q)
  · linear_combination one
  · linear_combination two
end Necklace
end CollatzLib.CycleShape.FiveRuns
