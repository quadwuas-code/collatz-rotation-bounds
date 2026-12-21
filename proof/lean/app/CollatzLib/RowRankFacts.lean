import CollatzLib.OneSlopeResult
import CollatzLib.PolynomialCap
import CollatzLib.RankActualWalk
namespace CollatzLib.CycleShape.RankCost
open Collatz

noncomputable def unitIndex (A B:Nat):Nat:=by
  classical
  exact if h:∃t h:Nat,0<t ∧ t<A ∧ 0<h ∧ h<B ∧ B*t=A*h+1
    then h.choose else 0

theorem unitIndex_spec {A B:Nat}(ap:1< A)(ab:A< B)(cop:A.Coprime B):
    ∃h:Nat,0<unitIndex A B ∧ unitIndex A B<A ∧ 0<h ∧ h<B ∧ B*unitIndex A B=A*h+1:=by
  have e:=unit_shift_exists ap ab cop
  rw [unitIndex,dif_pos e];exact e.choose_spec

structure ClockFacts (A B x:Nat):Prop where
  apos:0< A
  below:A< B
  above:B≤2*A
  closed:shortIter B x=x
  first:∀s,0< s→s< B→shortIter s x≠x
  time:hopTime A x=B
  weight:shortCount B x=A
  gap:3^A<2^B
  near:2^B≤2*3^A
  bits:x+1≤2^(157*(A.log2+1)+631)

/-- Extract every analytic, word and size input of the fixed-rise argument
from an ordinary primitive cycle through its true odd minimum. -/
theorem row_facts {A:Nat}(w:RowReturn A)(single:w.g=1)(odd:w.n%2=1)
    (minimum:∀j,w.n ≤ iterate j w.n):ClockFacts A w.B w.n:=by
  have a:oddSteps (trace w.k w.n)=A:=by simpa [single] using w.odd
  have b:halves (trace w.k w.n)=w.B:=by simpa [single] using w.half
  obtain ⟨ap,back,time,_⟩:=first_raw_hops odd w.hk w.ret w.first
  rw [a] at ap back time;rw [b] at time
  obtain ⟨short,ct,_,_⟩:=hop_bridge A w.n odd
  rw [time,back] at short;rw [time] at ct
  have len:=count_length w.k w.n;rw [a,b] at len
  have gap:=pow_gap w.hn w.hk w.ret;rw [a,b] at gap
  have below:A<w.B:=by
    by_contra! le
    have z:2^w.B≤(3:Nat)^A:=(Nat.pow_le_pow_right (by decide) le).trans (Nat.pow_le_pow_left (by decide) _)
    omega
  have above:w.B≤2*A:=by
    have c:=minimum_bound (m:=1) w.hn w.ret (fun j _=>iter_pos j w.hn)
    rw [a,b,one_pow,Nat.mul_one] at c
    change 2^w.B≤4^A at c
    have eu:(4:Nat)^A=2^(2*A):=by rw [pow_mul]; norm_num
    rw [eu] at c;exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp c
  have near:2^w.B≤2*3^A:=by
    rw [(reduced_single_exponent w).1];unfold firstHalf;rw [pow_succ,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by positivity))
  have floor (z:Nat)(old:z∈w.odds):w.n≤z:=by
    obtain ⟨j,_,eq,_⟩:=oddValues_mem (List.mem_toFinset.mp old);exact eq ▸ minimum j
  have cap: w.n≤2^(157*(A.log2+1)+630):=(PolynomialRows.bounds w Nat.lt_log2_self.le w.hn floor).1
  refine ⟨ap,below,above,short,?_,time,ct,gap,near,?_⟩
  · intro s sp sb ee
    have u:=shortCount_mono w.n sb.le;rw [ct] at u
    exact w.first _ (by omega) (by omega) ((raw_short_exact s w.n).trans ee)
  · rw [show 157*(A.log2+1)+631=(157*(A.log2+1)+630)+1 by omega,pow_succ]
    omega
end CollatzLib.CycleShape.RankCost
