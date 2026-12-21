import CollatzLib.FiveRunPrefix
namespace CollatzLib.CycleShape.FiveRuns
open Collatz
namespace Circuit
variable {a b m:Nat}

/-- The same endpoint may serve as the common factor on both residual
terms, on either side. The remaining two entries are pure powers times the
two neighboring nonzero signed quotients. -/
theorem four_terms (c:Circuit a b m)(j:Nat)(j5:j<5)(t:Nat)(t2:t≤1):
    let p:=c.pane j
    let n:=c.pane ((j+1)%5)
    let u:ℤ:=start n t
    (3:ℤ)^p.len*p.q-2^(extra p (1-t)+n.fee)*n.q-2^p.dy*u+2^p.dx*u=0:=by
  let p:=c.pane j;let n:=c.pane ((j+1)%5)
  have link:p.X=n.x ∧ p.Y=n.y:=by dsimp only [n];rw [c.wrap];exact c.link j j5
  have g:=p.qspec.2
  rw [link.1,link.2] at g
  have nxy:=n.qspec.1
  change 3^p.len*p.q-2^(extra p (1-t)+n.fee)*n.q-2^p.dy*(start n t:ℤ)+2^p.dx*(start n t:ℤ)=0
  interval_cases t <;> simp only [Nat.sub_zero,Nat.sub_self,start,extra,ite_true,one_ne_zero,ite_false,pow_add] <;>
    rw [g]
  · linear_combination (2:ℤ)^p.dy*nxy
  · linear_combination (2:ℤ)^p.dx*nxy

theorem end_coprime (c:Circuit a b m)(j:Nat)(j5:j<5)(t:Nat):
    (start (c.pane ((j+1)%5)) t).Coprime 6:=by
  rw [c.wrap];have lk:=c.link j j5
  by_cases eq:t=0
  · rw [start,if_pos eq,←lk.1];exact (c.pane j).Xcop
  · rw [start,if_neg eq,←lk.2];exact (c.pane j).Ycop

theorem end_mod3 {u:Nat}(cop:u.Coprime 6)(q:Nat):¬3∣2^q*u:=by
  have uc:u.Coprime 3:=cop.of_dvd_right (by decide:3∣6)
  have m3:¬3∣u:=(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp uc.symm
  intro bad;rcases Nat.prime_three.dvd_mul.mp bad with h|h
  · have v:=Nat.prime_three.dvd_of_dvd_pow h;omega
  · exact m3 h

/-- All two-term cancellations are impossible. Complements give the other
three from these three; nonzero terms together with the zero total handle
singletons and triples. -/
theorem three_nocancel {l u dx dy:Nat}{g:ℤ}(lp:0<l)(cop:u.Coprime 6)(up:0<u)
    (different:dx≠dy):
    (3:ℤ)^l*g≠2^dy*(u:ℤ) ∧ (3:ℤ)^l*g≠ -(2^dx*(u:ℤ)) ∧
    (2:ℤ)^dx*(u:ℤ)≠2^dy*(u:ℤ):=by
  have nd (r:Nat):¬(3:ℤ)∣2^r*(u:ℤ):=by exact_mod_cast end_mod3 cop r
  have d:(3:ℤ)∣3^l*g:=dvd_mul_of_dvd_left (dvd_pow_self 3 lp.ne') _
  constructor
  · intro eq;exact nd dy (eq ▸ d)
  constructor
  · intro eq;apply nd dx;exact (dvd_neg.mp (eq ▸ d))
  · intro eq
    have p:(0:ℤ)<u:=by exact_mod_cast up
    have res:(2:ℤ)^dx=2^dy:=mul_right_cancel₀ p.ne' eq
    have natEq:(2:Nat)^dx=2^dy:=by exact_mod_cast res
    exact different (Nat.pow_right_injective (by decide:2≤2) natEq)

end Circuit
end CollatzLib.CycleShape.FiveRuns
