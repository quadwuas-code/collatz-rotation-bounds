import CollatzLib.GeometricPhase
import CollatzLib.MinClockLag
namespace CollatzLib.CycleShape.TurnSpread
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

private theorem prod_comm_pow (x i j:Nat):(x^i)^j=(x^j)^i:=by rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm i]

/-- Individual sharp permutation rank price. If the jth prefix multiplier
has not yet contracted, its affine summand is dominated by R^r/D^r times
the final dyadic denominator, where r=Bj mod A, for every 2R^A≥D^A.
Pure integer arithmetic; no approximation of a logarithm. -/
theorem rank_summand {A B g j h D R:Nat}(ap:0<A)(js:j≤g*A)
    (slope:3^A≤2^B)(early:2^h≤3^j)(root:D^A≤2*R^A):
    (3^(g*A-j)*2^h)*D^(B*j%A)≤2^(g*B)*R^(B*j%A):=by
  let r:=B*j%A;let s:=g*A;let q:=2^(g*B)
  let U:=3^(s-j)*2^h
  have hx:A*h≤B*j:=by
    apply (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
    calc
      _=(2^h)^A:=by rw [←Nat.pow_mul,Nat.mul_comm]
      _≤(3^j)^A:=Nat.pow_le_pow_left early _
      _=(3^A)^j:=prod_comm_pow ..
      _≤(2^B)^j:=Nat.pow_le_pow_left slope _
      _=_:=by rw [←Nat.pow_mul]
  have div:h≤B*j/A:=(Nat.le_div_iff_mul_le ap).mpr (by rwa [Nat.mul_comm])
  have mul:=Nat.mul_le_mul_left A div
  have hxr:r+h*A≤B*j:=by
    have a:=Nat.mod_add_div (B*j) A
    dsimp only [r];rw [Nat.mul_comm h];omega
  have upper:2^r*U^A≤q^A:=by
    have a:3^((s-j)*A)≤2^(B*(s-j)):=by
      rw [Nat.mul_comm (s-j),Nat.pow_mul,Nat.pow_mul]
      exact Nat.pow_le_pow_left slope _
    have exp:r+h*A+B*(s-j)≤g*B*A:=by
      have J:j+(s-j)=s:=Nat.add_sub_of_le js
      calc
        _≤B*j+B*(s-j):=Nat.add_le_add_right hxr _
        _=B*s:=by rw [←Nat.mul_add,J]
        _=_:=by dsimp only [s];ring
    calc
      _=3^((s-j)*A)*2^(r+h*A):=by dsimp only [U];rw [Nat.mul_pow,Nat.pow_add,Nat.pow_mul,Nat.pow_mul];ring
      _≤2^(B*(s-j))*2^(r+h*A):=Nat.mul_le_mul_right _ a
      _=2^(r+h*A+B*(s-j)):=by rw [Nat.pow_add];ring
      _≤2^(g*B*A):=Nat.pow_le_pow_right (by decide) exp
      _=_:=by dsimp only [q];rw [Nat.pow_mul]
  have root':(D^A)^r≤2^r*(R^A)^r:=by simpa only [Nat.mul_pow] using Nat.pow_le_pow_left root r
  change U*D^r≤q*R^r
  apply (Nat.pow_le_pow_iff_left ap.ne').mp
  calc
    _=U^A*(D^A)^r:=by rw [Nat.mul_pow,prod_comm_pow D r A]
    _≤U^A*(2^r*(R^A)^r):=Nat.mul_le_mul_left _ root'
    _=(2^r*U^A)*(R^A)^r:=by ring
    _≤q^A*(R^A)^r:=Nat.mul_le_mul_right _ upper
    _=_:=by rw [Nat.mul_pow,prod_comm_pow R r A]

private theorem perm_sum {A B:Nat}(ap:0<A)(cop:A.Coprime B)(f:Nat→Nat):
    ∑i∈Finset.range A,f (B*i%A)=∑i∈Finset.range A,f i:=by
  let u:Fin A→Fin A:=fun i=>⟨B*i.val%A,Nat.mod_lt _ ap⟩
  have sep:Function.Injective u:=by
    intro i j eq;have e:=congrArg Fin.val eq
    have mod0:B*i.val ≡ B*j.val [MOD A]:=e
    have same:=Nat.ModEq.cancel_left_of_coprime cop.gcd_eq_one mod0
    apply Fin.ext;change i.val%A=j.val%A at same
    rwa [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at same
  let e:=Equiv.ofBijective u ⟨sep,Finite.injective_iff_surjective.mp sep⟩
  have eq:=e.sum_comp (fun i:Fin A=>f i.val)
  change (∑i:Fin A,f (B*i.val%A))=∑i:Fin A,f i.val at eq
  exact ((Fin.sum_univ_eq_sum_range (fun i=>f (B*i%A)) A).symm.trans eq).trans (Fin.sum_univ_eq_sum_range f A)

theorem perm_copies {A B:Nat}(ap:0<A)(cop:A.Coprime B)(g:Nat)(f:Nat→Nat):
    ∑i∈Finset.range (g*A),f (B*i%A)=g*(∑i∈Finset.range A,f i):=by
  induction g with
  | zero=>simp
  | succ g ih=>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Nat.succ_mul]
    congr 1
    have shift (j:Nat):B*(g*A+j)%A=B*j%A:=by
      rw [Nat.mul_add,←Nat.mul_assoc,Nat.mul_comm (B*g) A,Nat.mul_add_mod_self_left]
    simp_rw [shift];exact perm_sum ap cop f

/-- Natural geometric identity written without a truncated subtraction. -/
theorem paired_geom (n C R:Nat):
    C*(∑j∈Finset.range n,R^j*(R+C)^(n-1-j))+R^n=(R+C)^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,Nat.pow_zero,Nat.mul_one]
    have step:(∑j∈Finset.range n,R^j*(R+C)^(n-j))=
        (R+C)*(∑j∈Finset.range n,R^j*(R+C)^(n-1-j)):=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj
      rw [show n-j=n-1-j+1 by have t:=Finset.mem_range.mp hj;omega,Nat.pow_succ];ring
    rw [step,Nat.pow_succ,Nat.pow_succ]
    nlinarith only [congrArg (fun z=>(R+C)*z) ih]

/-- Total real-trajectory fee for the first nonexpanding coefficient
prefix. All positions and permutations are exact; this is not a
modelled distribution of true trajectory clocks. -/
theorem envelope {A B g D C R:Nat}(ap:0<A)(cop:A.Coprime B)
    (slope:3^A≤2^B)(sum0:R+C=D)(root:D^A≤2*R^A)(dp:0<D)(J:Nat→Nat)
    (no:∀j<g*A,2^(J j)≤3^j):
    2*C*(∑j∈Finset.range (g*A),3^(g*A-j)*2^(J j))≤2^(g*B)*g*D:=by
  let q:=2^(g*B);let s:=g*A
  let U:=fun j=>3^(s-j)*2^(J j)
  let F:=fun r=>R^r*D^(A-1-r)
  let L:=∑j∈Finset.range s,U j
  have single (j:Nat)(hs:j∈Finset.range s):U j*D^(A-1)≤q*F (B*j%A):=by
    let r:=B*j%A
    have ra:r<A:=Nat.mod_lt _ ap
    have h:=rank_summand (B:=B) (g:=g) (D:=D) (R:=R) ap (Finset.mem_range.mp hs).le slope (no j (Finset.mem_range.mp hs)) root
    have eq:r+(A-1-r)=A-1:=by omega
    change U j*D^r≤q*R^r at h
    have z:=Nat.mul_le_mul_right (D^(A-1-r)) h
    calc
      _=(U j*D^r)*D^(A-1-r):=by rw [Nat.mul_assoc (U j) (D^r),←Nat.pow_add,eq]
      _≤(q*R^r)*D^(A-1-r):=z
      _=_:=by dsimp only [F,r];ring
  have bound:L*D^(A-1)≤q*g*(∑i∈Finset.range A,F i):=by
    have h:=Finset.sum_le_sum single
    rw [←Finset.sum_mul,←Finset.mul_sum,perm_copies ap cop g F] at h
    simpa only [Nat.mul_assoc] using h
  have geo:C*(∑i∈Finset.range A,F i)+R^A=D^A:=by
    simpa only [F,sum0] using paired_geom A C R
  have fee:2*(C*(∑i∈Finset.range A,F i))≤D^A:=by omega
  have fin:=Nat.mul_le_mul_left (q*g) fee
  have z:=Nat.mul_le_mul_left (2*C) bound
  have endp:(2*C*L)*D^(A-1)≤(q*g*D)*D^(A-1):=by
    calc
      _≤(q*g)*(2*(C*(∑i∈Finset.range A,F i))):=by nlinarith only [z]
      _≤(q*g)*D^A:=fin
      _=_:=by rw [show A=A-1+1 by omega] at ⊢;simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  exact (Nat.mul_le_mul_right_iff (Nat.pow_pos dp)).mp endp
end CollatzLib.CycleShape.TurnSpread
