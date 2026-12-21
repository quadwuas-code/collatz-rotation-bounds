import CollatzLib.RankEnvelopeCore
import CollatzLib.MinimumWord
import CollatzLib.PackedConeCoordinates

namespace CollatzLib.CycleShape.TurnSpread
set_option maxHeartbeats 2100000
set_option maxRecDepth 20000

/-- Exact witness-free envelope, useful as a universally valid computable
upper bound on m if the first nonexpanding prefix sustains the start. -/
def dreamFee (s:Nat):Nat:=∑j∈Finset.range s,3^(s-1-j)*2^((3^j).log2)

theorem exact_first_limit {m s:Nat}(odd:m%2=1)(no:∀j< s,2^hopTime j m≤3^j):
    2^hopTime s m*hopIter s m≤3^s*m+dreamFee s:=by
  let v:=oddWord s m
  have len:v.length=s:=oddWord_length ..
  have word:=word_affine (oddWord_follows s m odd)
  change 2^(clock v)*hopIter s m=3^v.length*m+offset v at word
  rw [len,oddWord_clock _ _ odd] at word
  apply word.le.trans;apply Nat.add_le_add_left
  rw [offset_terms,len];apply Finset.sum_le_sum;intro j hj
  have js:=Finset.mem_range.mp hj
  dsimp only [v];rw [oddWord_take js.le,oddWord_clock _ _ odd]
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_right (by decide)
  exact (Nat.le_log2 (by positivity:3^j≠0)).mpr (no j js)

/-- First coefficient crossing, before any coefficient at a shorter prefix
has crossed: no fixed height limit, cycle hypothesis, width cutoff or
statistical model. Even the dynamics may be an arbitrary positive orbit. -/
theorem first_reduced_fee {m A B g D C R:Nat}(odd:m%2=1)(ap:0< A)(cop:A.Coprime B)
    (slope:3^A≤2^B)(sum0:R+C=D)(root:D^A≤2*R^A)(dp:0< D)
    (clock_eq:hopTime (g*A) m=g*B)(no:∀j< g*A,2^hopTime j m≤3^j):
    6*C*(2^(g*B)*hopIter (g*A) m) ≤6*C*(3^(g*A)*m)+2^(g*B)*g*D:=by
  let s:=g*A
  let v:=oddWord s m
  have len:v.length=s:=oddWord_length ..
  let J:=fun j=> hopTime j m
  have z:=envelope ap cop slope sum0 root dp J no
  have id:3*offset v=∑j∈Finset.range s,3^(s-j)*2^J j:=by
    rw [offset_terms,len,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro j hj
    have js:=Finset.mem_range.mp hj
    dsimp only [v];rw [oddWord_take js.le,oddWord_clock _ _ odd]
    rw [show s-j=(s-1-j)+1 by omega,Nat.pow_succ]
    dsimp only [J];ring
  change 2*C*(∑j∈Finset.range s,3^(s-j)*2^J j)≤_ at z
  rw [←id] at z
  have eq:=word_affine (oddWord_follows s m odd)
  change 2^clock v*hopIter s m=3^v.length*m+offset v at eq
  rw [len,oddWord_clock _ _ odd,clock_eq] at eq
  change 6*C*(2^(g*B)*hopIter s m)≤6*C*(3^s*m)+_
  rw [eq];nlinarith only [z]

/-- The positive orbit's product bound on any segment whose source
values stay above M. This applies before its first true descent. -/
theorem segment_power {M m:Nat}(s:Nat)(floor_:∀j< s,M≤ hopIter j m):
    2^hopTime s m*M^s*hopIter s m≤(3*M+1)^s*m:=by
  induction s generalizing m with
  | zero=> simp [hopIter,hopTime]
  | succ s ih=>
    have l:M≤ m:=floor_ 0 (by omega)
    have tail:=ih (m:=hop m) (fun j h=> floor_ (j+1) (by omega))
    have frac:= (hop_factor m).1
    have z:=Nat.mul_le_mul_left (2^hopExp m*M) tail
    have mu:M*(3*m+1)≤(3*M+1)*m:=by nlinarith only [l]
    have v:=Nat.mul_le_mul_left ((3*M+1)^s) mu
    simp only [hopTime,hopIter,Nat.pow_add,Nat.pow_succ]
    calc
      _≤(3*M+1)^s*(M*(2^hopExp m*hop m)):=by nlinarith only [z]
      _≤_:=by rw [←frac];nlinarith only [v]

/-- A nonexpanding first coefficient has not already slipped below the
initial value: positive affine terms give this automatically. -/
theorem before_first_floor {s m:Nat}(odd:m%2=1)(no:∀j< s,2^hopTime j m≤3^j):
    ∀j< s,m≤ hopIter j m:=by
  intro j h
  have w:=word_affine (oddWord_follows j m odd)
  rw [oddWord_clock _ _ odd,oddWord_length] at w
  have a:=Nat.mul_le_mul_right m (no j h)
  apply (Nat.mul_le_mul_left_iff (Nat.two_pow_pos (hopTime j m))).mp
  omega

/-- Gap to the least candidate rational when no true descent has yet
occurred at the prefix in question. -/
theorem first_cone {s m M:Nat}(odd:m%2=1)(sp:0< s)(min0:M≤ m)
    (no:∀j< s,2^hopTime j m≤3^j)(stall:m≤ hopIter s m):
    2^hopTime s m*M^s≤(3*M+1)^s:=by
  have floor_:=before_first_floor odd no
  have bound:=segment_power s (fun j h=> min0.trans (floor_ j h))
  have p:=Nat.mul_le_mul_left (2^hopTime s m*M^s) stall
  exact (Nat.mul_le_mul_right_iff (by omega:0< m)).mp (p.trans bound)
end CollatzLib.CycleShape.TurnSpread
