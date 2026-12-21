import CollatzLib.OddCompression
namespace CollatzLib.BasinWordBarrier
open CollatzLib.CycleShape
set_option maxHeartbeats 1000000

/-- Last odd value before the edge to 1: 3·bank n+1 = 4^n. -/
def bank : Nat → Nat
  | 0 => 0
  | n+1 => 4*bank n+1

theorem bank_eq (n:Nat):3*bank n+1=4^n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [bank,Nat.pow_succ,←ih];ring

theorem bank_add (n k:Nat):bank (n+k)=bank n+4^n*bank k:=by
  induction k with
  | zero=>simp [bank]
  | succ k ih=>rw [Nat.add_succ,bank,ih,bank,←bank_eq n];ring

private theorem bank_ge (n:Nat):n≤bank n:=by
  induction n with
  | zero=>decide
  | succ n ih=>rw [bank];omega

private theorem bank_power (d:Nat):∃h:Nat,bank (3^d)=3^d*(3*h+1):=by
  induction d with
  | zero=>exact ⟨0,rfl⟩
  | succ d ih=>
    obtain ⟨h,eq⟩:=ih
    let a:=3^d
    have fact:4^a=3*bank a+1:=(bank_eq _).symm
    have tr:bank (a+a+a)=bank a*(3*(3*(bank a)^2+3*bank a+1)):=by
      rw [bank_add (a+a),bank_add a,Nat.pow_add,fact];ring
    rw [Nat.pow_succ,show 3^d*3=a+a+a by dsimp only [a];omega,tr]
    let z:=(bank a)^2+bank a
    refine ⟨h+z+3*h*z,?_⟩
    change bank a*(3*(3*(bank a)^2+3*bank a+1))=(a+a+a)*(3*(h+z+3*h*z)+1)
    have be:bank a=a*(3*h+1):=eq
    dsimp only [z];rw [be];ring

theorem jump (d n:Nat):∃h:Nat,bank (n+3^d)=bank n+3^d*(3*h+1):=by
  obtain ⟨v,eq⟩:=bank_power d
  refine ⟨bank n+v+3*bank n*v,?_⟩
  rw [bank_add,eq,←bank_eq n];ring

/-- Arithmetic progressions with a high lower endpoint, not just residue
classes. No claim about the distribution of all other starts. -/
theorem bank_progression (d r L:Nat):
    ∃n j:Nat,0<n ∧ L<bank n ∧ bank n=r+3^d*j:=by
  induction d with
  | zero=>
    let n:=L+r+1
    have le:=bank_ge n
    refine ⟨n,bank n-r,by dsimp [n];omega,by dsimp [n] at *;omega,?_⟩
    dsimp only [n] at *;simp only [Nat.pow_zero,Nat.one_mul];omega
  | succ d ih=>
    obtain ⟨n,j,hp,hl,eq⟩:=ih
    obtain ⟨a,j1⟩:=jump d n
    obtain ⟨b,j2⟩:=jump d (n+3^d)
    let k:=j+(3*a+1)
    let t:=k+(3*b+1)
    have h1:bank (n+3^d)=r+3^d*k:=by rw [j1,eq];dsimp only [k];ring
    have h2:bank (n+3^d+3^d)=r+3^d*t:=by rw [j2,h1];dsimp only [t];ring
    have solve (N v:Nat)(np:0<N)(lo:L<bank N)(E:bank N=r+3^d*v)(div:v%3=0):
        ∃n j:Nat,0<n ∧ L<bank n ∧ bank n=r+3^(d+1)*j:=by
      exact ⟨N,v/3,np,lo,by rw [E,Nat.pow_succ,Nat.mul_assoc,show 3*(v/3)=v by omega]⟩
    have first:bank n≤bank (n+3^d):=by rw [j1];exact Nat.le_add_right .. 
    have second:bank (n+3^d)≤bank (n+3^d+3^d):=by rw [j2];exact Nat.le_add_right ..
    by_cases h:j%3=0
    · exact solve n j hp hl eq h
    by_cases h':k%3=0
    · exact solve (n+3^d) k (Nat.add_pos_left hp _) (hl.trans_le first) h1 h'
    · exact solve (n+3^d+3^d) t (Nat.add_pos_left (Nat.add_pos_left hp _) _) (hl.trans_le (first.trans second)) h2 (by dsimp only [t,k] at *;omega)

/-- Match the next required valuation exactly while preserving a
higher ternary starting progression (an elementary doubling lift). -/
private theorem solve_doubling (q v e:Nat)(odd:q%2=1):∃a b:Nat,2^e*a=v+q*b:=by
  induction e with
  | zero=>exact ⟨v,0,by simp⟩
  | succ e ih=>
    obtain ⟨a,b,eq⟩:=ih
    by_cases h:a%2=0
    · exact ⟨a/2,b,by rw [Nat.pow_succ,Nat.mul_assoc,show 2*(a/2)=a by omega,eq]⟩
    · refine ⟨(a+q)/2,b+2^e,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc,show 2*((a+q)/2)=a+q by omega,Nat.mul_add,Nat.mul_add,eq];ring

/-- List entries are excess exponents: e denotes exactly e+1 halvings.
Odd endpoints ensure these are actual exponents, not divisibility tests. -/
inductive Follows : List Nat→Nat→Nat→Prop
| nil {x:Nat}(odd:x%2=1):Follows [] x x
| cons {w:List Nat}{e x y z:Nat}(odd:x%2=1)(step:2^(e+1)*y=3*x+1)(rest:Follows w y z):
    Follows (e::w) x z

theorem Follows.odd_start {w:List Nat}{x y:Nat}(p:Follows w x y):x%2=1:=by cases p <;> assumption

/-- Every finite word is actually realized on arbitrarily high odd starts
in every *ternary* progression, followed by just one odd update to 1. -/
theorem basin_word (w:List Nat)(d r L:Nat):
    ∃x j n:Nat,L<x ∧ x=r+3^d*j ∧ 0<n ∧ Follows w x (bank n):=by
  induction w generalizing d r L with
  | nil=>
    obtain ⟨n,j,np,hi,eq⟩:=bank_progression d r L
    refine ⟨bank n,j,n,hi,eq,np,.nil ?_⟩
    cases n with
    | zero=>omega
    | succ n=>rw [bank];omega
  | cons e w ih=>
    have odd:(3:Nat)^(d+1)%2=1:=by
      simpa only [Nat.ModEq,one_pow,show 1%2=1 by decide] using ((by decide : 3 ≡ 1 [MOD 2]).pow (d+1))
    obtain ⟨b,t,sol⟩:=solve_doubling (3^(d+1)) (3*r+1) (e+1) odd
    obtain ⟨y,j,n,hi,eq,np,follow⟩:=ih (d+1) b (3*L+2)
    let J:=t+2^(e+1)*j
    let x:=r+3^d*J
    have edge:2^(e+1)*y=3*x+1:=by
      rw [eq,Nat.mul_add,sol,show (3:Nat)^(d+1)=3^d*3 by rw [Nat.pow_succ]]
      dsimp only [x,J];ring
    have xp:L<x:=by have ge:=Nat.le_mul_of_pos_left y (Nat.two_pow_pos (e+1));omega
    have oddx:x%2=1:=by
      rw [Nat.pow_succ,show 2^e*2*y=2*(2^e*y) by ring] at edge
      omega
    exact ⟨x,J,n,xp,rfl,np,.cons oddx edge follow⟩

theorem one_more {w:List Nat}{x n:Nat}(p:Follows w x (bank n))(np:0<n):
    ∃F:Nat,0<F ∧ 3*bank n+1=2^F ∧ Follows w x (bank n):=by
  exact ⟨2*n,by omega,by rw [bank_eq, Nat.pow_mul],p⟩
private theorem odd_cofactor {a b x y:Nat}(ox:x%2=1)(oy:y%2=1)(eq:2^a*x=2^b*y):x=y:=by
  induction a generalizing b with
  | zero=>
    cases b with
    | zero=>simpa using eq
    | succ b=>rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ] at eq
              have z:2^b*2*y=2*(2^b*y):=by ring
              omega
  | succ a ih=>
    cases b with
    | zero=>rw [Nat.pow_zero,Nat.one_mul,Nat.pow_succ] at eq
            have z:2^a*2*x=2*(2^a*x):=by ring
            omega
    | succ b=>
      apply ih (b:=b)
      rw [Nat.pow_succ,Nat.pow_succ,show 2^a*2*x=2*(2^a*x) by ring,
        show 2^b*2*y=2*(2^b*y) by ring] at eq
      omega

private theorem next_of_edge {x y e:Nat}(odd:y%2=1)(ed:2^e*y=3*x+1):hop x=y:=
  odd_cofactor (hop_factor x).2 odd ((hop_factor x).1.symm.trans ed.symm)

theorem Follows.finishes {w:List Nat}{x n:Nat}(p:Follows w x (bank n))(np:0<n):
    hopIter (w.length+1) x=1:=by
  have more {s t:Nat}{v:List Nat}(q:Follows v s t):hopIter (v.length+1) s=hop t:=by
    induction q with
    | nil h=>rfl
    | cons h ed rest ih=>
      change hopIter (_+1) (hop _)=_
      rw [next_of_edge rest.odd_start ed];exact ih
  rw [more p]
  apply next_of_edge (e:=2*n) (by decide)
  rw [Nat.mul_one,bank_eq,Nat.pow_mul]

end CollatzLib.BasinWordBarrier
