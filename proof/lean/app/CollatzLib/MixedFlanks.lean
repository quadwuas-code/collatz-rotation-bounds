import CollatzLib.TurnSpread
import CollatzLib.BasinWordBarrier
namespace CollatzLib.CycleShape.TurnSpread
open CollatzLib.BasinWordBarrier
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

/-- Word entries are excess valuations: e denotes a divisor 2^(e+1). -/
def clock : List Nat→Nat
| []=>0
| e::w=>e+1+clock w

def offset : List Nat→Nat
| []=>0
| e::w=>3^w.length+2^(e+1)*offset w

theorem clock_append (u v:List Nat):clock (u++v)=clock u+clock v:=by
  induction u with
  | nil=>simp [clock]
  | cons e u ih=>simp only [List.cons_append,clock,ih];omega

theorem offset_append (u v:List Nat):
    offset (u++v)=3^v.length*offset u+2^(clock u)*offset v:=by
  induction u with
  | nil=>simp [offset,clock]
  | cons e u ih=>simp only [List.cons_append,offset,clock,List.length_append,Nat.pow_add,ih];ring

theorem clock_length (w:List Nat):w.length≤clock w:=by
  induction w with | nil=>decide | cons e w ih=>simp only [List.length_cons,clock];omega

theorem offset_pos {w:List Nat}(h:0<w.length):0<offset w:=by
  cases w with | nil=>simp at h | cons e w=>simp only [offset];positivity

theorem word_affine {x y:Nat}{w:List Nat}(h:Follows w x y):
    2^(clock w)*y=3^w.length*x+offset w:=by
  induction h with
  | nil h=>simp [offset,clock]
  | @cons w e x y z ox edge _ ih=>
    simp only [clock,offset,Nat.pow_add,List.length_cons,Nat.pow_succ]
    calc
      _=(2^(e+1))*(2^(clock w)*z):=by ring
      _=3^w.length*(2^(e+1)*y)+2^(e+1)*offset w:=by rw [ih];ring
      _=_:=by rw [edge];ring

/-- A uniform upper bound on the affine displacement of any honest
positive-valuation word. The envelope is attained by all exponents one. -/
theorem gain_envelope (w:List Nat):
    2^w.length*(offset w+2^(clock w))≤3^w.length*2^(clock w):=by
  induction w with
  | nil=>decide
  | cons e w ih=>
    let n:=w.length;let E:=2^(e+1);let Q:=2^(clock w)
    have pq:(2:Nat)^n≤Q:=Nat.pow_le_pow_right (by decide) (clock_length w)
    have en:2≤E:=by exact Nat.pow_le_pow_right (by decide:0<2) (by omega:1≤e+1)
    have h:(2:Nat)^(n+1)≤E*Q:=by
      rw [Nat.pow_succ,Nat.mul_comm];exact Nat.mul_le_mul en pq
    change 2^(n+1)*(3^n+E*offset w+2^(e+1+clock w))≤3^(n+1)*2^(e+1+clock w)
    rw [Nat.pow_add 2 (e+1) (clock w)]
    change 2^(n+1)*(3^n+E*offset w+E*Q)≤3^(n+1)*(E*Q)
    calc
      _=2^(n+1)*3^n+2*E*(2^n*(offset w+Q)):=by rw [Nat.pow_succ];ring
      _≤(E*Q)*3^n+2*E*(3^n*Q):=Nat.add_le_add (Nat.mul_le_mul_right _ h) (Nat.mul_le_mul_left _ ih)
      _=_:=by rw [Nat.pow_succ];ring

/-- Ordinary cycle integrality converted into a lower bound for the
effective price range of any common-prefix/common-suffix word family. -/
theorem common_flank_spread {g k s W:Nat}(g2:1<g)(h t:List Nat)(variants:Nat→List Nat)(X:Nat→Nat)
    (lengths:∀i,(variants i).length=k)(clocks:∀i,clock (variants i)=s)
    (lengthPos:0<h.length+k+t.length)(ret:∀i,X (i+g)=X i)
    (path:∀i,Follows ((h++variants i)++t) (X i) (X (i+1)))
    (inj:∀i<g,∀j<g,X i=X j→i=j)(range_:∀i,offset (variants i)≤W):
    2^(clock h+s+clock t)+3^(h.length+k+t.length)≤W:=by
  let A:=h.length+k+t.length;let B:=clock h+s+clock t
  let p:=3^A;let q:=2^B
  let K:=3^t.length*2^(clock h)
  let C:=3^(k+t.length)*offset h+2^(clock h+s)*offset t
  let T:=fun i=>offset ((h++variants i)++t)
  have eq (i:Nat):T i=C+K*offset (variants i):=by
    dsimp only [T,C,K]
    simp only [offset_append,clock_append,List.length_append,lengths,clocks,Nat.pow_add];ring
  have step (i:Nat):q*X (i+1)=p*X i+T i:=by
    have a:=word_affine (path i)
    simpa only [q,p,B,A,T,clock_append,List.length_append,lengths,clocks] using a
  have bp:0<B:=by
    have h0:=clock_length h;have t0:=clock_length t
    have v:=clock_length (variants 0);rw [clocks,lengths] at v
    dsimp only [B];omega
  have tp (i:Nat):0<T i:=by apply offset_pos;simp only [List.length_append,lengths];exact lengthPos
  have gap:p<q:=by
    by_contra! bad
    have rise (i:Nat):X i<X (i+1):=by
      have a:=Nat.mul_le_mul_right (X i) bad
      have lt:q*X i<q*X (i+1):=by rw [step];have z:=tp i;omega
      exact (Nat.mul_lt_mul_left (by dsimp [q];positivity)).mp lt
    have inc:= (strictMono_nat_of_lt_succ rise) (by omega:0<g)
    have close:X g=X 0:=by simpa using ret 0
    omega
  have gg:0<g:=by omega
  have big:3^(A*g)<2^(B*g):=by rw [Nat.pow_mul,Nat.pow_mul];exact Nat.pow_lt_pow_left gap (by omega)
  have cop:(q^g-p^g).Coprime K:=by
    obtain ⟨v,w⟩:=gap_coprime (Nat.mul_pos lengthPos gg) (Nat.mul_pos bp gg) big
    dsimp only [q,p,K];rw [←Nat.pow_mul,←Nat.pow_mul]
    exact (w.pow_right _).mul_right (v.pow_right _)
  exact spread_after_cancellation g2 gap.le (by dsimp [K];positivity) cop X T ret step inj
    (fun i=>⟨_,range_ i,eq i⟩)

/-- No distinct primitive block orbit may vary exclusively inside a
window satisfying 3^k≤2^(k+exterior halving time). The k varying
valuations and the number of candidate words are completely unrestricted. -/
theorem wide_variation_required {g k s:Nat}(g2:1<g)(h t:List Nat)(variants:Nat→List Nat)(X:Nat→Nat)
    (lengths:∀i,(variants i).length=k)(clocks:∀i,clock (variants i)=s)
    (lengthPos:0<h.length+k+t.length)(ret:∀i,X (i+g)=X i)
    (path:∀i,Follows ((h++variants i)++t) (X i) (X (i+1)))
    (inj:∀i<g,∀j<g,X i=X j→i=j):2^(k+clock h+clock t)<3^k:=by
  by_contra! bound
  let q:=2^(clock h+s+clock t)
  have upper (i:Nat):offset (variants i)≤q:=by
    have base:=gain_envelope (variants i);rw [lengths,clocks] at base
    have endp:3^k*2^s≤2^k*q:=by
      apply (Nat.mul_le_mul_right (2^s) bound).trans_eq
      dsimp only [q];rw [←Nat.pow_add,←Nat.pow_add];congr 1;omega
    have out:offset (variants i)+2^s≤q:=(Nat.mul_le_mul_left_iff (Nat.two_pow_pos k)).mp (base.trans endp)
    exact (Nat.le_add_right (offset (variants i)) (2^s)).trans out
  have no:=common_flank_spread g2 h t variants X lengths clocks lengthPos ret path inj upper
  have p:0<(3:Nat)^(h.length+k+t.length):=Nat.pow_pos (by decide)
  change q+_≤q at no
  omega
theorem affected_span {g k s:Nat}(g2:1<g)(h t:List Nat)(variants:Nat→List Nat)(X:Nat→Nat)
    (lengths:∀i,(variants i).length=k)(clocks:∀i,clock (variants i)=s)
    (lengthPos:0<h.length+k+t.length)(ret:∀i,X (i+g)=X i)
    (path:∀i,Follows ((h++variants i)++t) (X i) (X (i+1)))
    (inj:∀i<g,∀j<g,X i=X j→i=j):2^(h.length+k+t.length)<3^k:=by
  apply lt_of_le_of_lt _ (wide_variation_required g2 h t variants X lengths clocks lengthPos ret path inj)
  apply Nat.pow_le_pow_right (by decide)
  have a:=clock_length h;have b:=clock_length t;omega
end CollatzLib.CycleShape.TurnSpread
