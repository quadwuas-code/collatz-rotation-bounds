import CollatzLib.ResonantCrossings
import CollatzLib.OneSlopeResult

namespace CollatzLib.CycleShape
open Collatz

/-- One-sided strictness is the positive +1, not a parity distribution. -/
theorem hop_strict_dilation {s:ℕ} (sp:0< s) (x:ℕ):
    3^s*x < 2^hopTime s x*hopIter s x:=by
  have weak (t z:ℕ):3^t*z ≤ 2^hopTime t z*hopIter t z:=by
    induction t generalizing z with
    | zero=>simp [hopTime,hopIter]
    | succ t ih=>
      have f:=(hop_factor z).1
      have p:=Nat.mul_le_mul_left (2^hopExp z) (ih (hop z))
      have q:=congrArg (fun v=>3^t*v) f
      simp only [hopTime,hopIter,pow_add,pow_succ]
      nlinarith only [q,p,Nat.zero_le (3^t)]
  obtain ⟨t,rfl⟩:=Nat.exists_eq_succ_of_ne_zero sp.ne'
  have f:=(hop_factor x).1
  have p:=Nat.mul_le_mul_left (2^hopExp x) (weak t (hop x))
  have q:=congrArg (fun v=>3^t*v) f
  have tp:0< 3^t:=by positivity
  simp only [hopTime,hopIter,pow_add,pow_succ]
  nlinarith only [q,p,tp]

/-- The segment beginning one odd tick later has the very same length.
Clearing just its two boundary odd steps gives the strict lower
dilation for the two raw odd successors. -/
theorem hop_strict_dilation_next {s x:ℕ} (sp:0< s):
    3^s*(3*x+1) < 2^hopTime s x*(3*hopIter s x+1):=by
  have c:=congrArg (fun k=>hopTime k x) (Nat.add_comm 1 s)
  change hopTime (1+s) x=hopTime (s+1) x at c
  rw [(hop_chain 1 s x).2,(hop_chain s 1 x).2] at c
  simp only [hopTime,Nat.add_zero,hopIter] at c
  have v:=congrArg (fun k=>hopIter k x) (Nat.add_comm 1 s)
  change hopIter (1+s) x=hopIter (s+1) x at v
  rw [(hop_chain 1 s x).1,(hop_chain s 1 x).1] at v
  simp only [hopIter] at v
  have q:=Nat.mul_lt_mul_of_pos_left (hop_strict_dilation sp (hop x)) (Nat.two_pow_pos (hopExp x))
  rw [v] at q
  rw [(hop_factor x).1,(hop_factor (hopIter s x)).1]
  have z:=congrArg (fun t=>2^t) c
  rw [pow_add,pow_add] at z
  nlinarith only [q,congrArg (fun t=>t*hop (hopIter s x)) z]

/-- A genuine lift crossing at lag s charges BOTH sides of a partition
of the period. Hence (without any width, rank or coprimality premise)
the row must split with no carry into lag s and complementary lag a-s. -/
theorem crossing_lag_no_carry {a s x b d:ℕ} (xp:0< x) (sp:0< s) (sa:s< a)
    (ret:hopIter a x=x) (time:hopTime a x=b) (minimal:b=firstHalf a)
    (src:2^d*x< hopIter s x) (dst:3*hopIter s x+1< 2^d*(3*x+1)):
    hopTime s x+d=firstHalf s ∧ firstHalf s+firstHalf (a-s)=b:=by
  let y:=hopIter s x;let h:=hopTime s x;let u:=hopTime (a-s) y
  have up:=hop_strict_dilation_next (x:=x) sp
  have t:=Nat.mul_lt_mul_of_pos_left dst (Nat.two_pow_pos h)
  have p:3^s< 2^(h+d):=by
    apply (Nat.mul_lt_mul_right (by positivity:0< 3*x+1)).mp
    rw [pow_add];dsimp only [h] at *;nlinarith only [up,t]
  have l:firstHalf s ≤ h+d:=(Nat.log2_lt (by positivity:3^s≠0)).mpr p
  have dec:s+(a-s)=a:=Nat.add_sub_of_le sa.le
  have endy:hopIter (a-s) y=x:=by rw [←(hop_chain s (a-s) x).1,dec,ret]
  have clockSum:h+u=b:=by rw [←(hop_chain s (a-s) x).2,dec,time]
  have rest:=hop_strict_dilation (show 0< a-s by omega) y
  rw [endy] at rest
  have g:=Nat.mul_lt_mul_of_pos_left src (by positivity:0< 3^(a-s))
  have low:3^(a-s)*2^d< 2^u:=by
    apply (Nat.mul_lt_mul_right xp).mp;dsimp only [y,u] at *;nlinarith only [g,rest]
  have du:d ≤ u:=by
    have v:1 ≤ 3^(a-s):=Nat.one_le_pow _ _ (by decide)
    have m:=Nat.mul_le_mul_right (2^d) v
    have small:2^d< 2^u:=by simpa using lt_of_le_of_lt m low
    exact (Nat.pow_lt_pow_iff_right (by decide:1< 2)).mp small |>.le
  have ug:3^(a-s)< 2^(u-d):=by
    apply (Nat.mul_lt_mul_right (Nat.two_pow_pos d)).mp
    rwa [←pow_add,Nat.sub_add_cancel du]
  have r:firstHalf (a-s) ≤ u-d:=(Nat.log2_lt (by positivity:3^(a-s)≠0)).mpr ug
  have pa:3^a< 2^(firstHalf s+firstHalf (a-s)):=by
    rw [←show 3^s*3^(a-s)=3^a by rw [←pow_add,dec],pow_add]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_sub_pos (rowGap_pos s)) (by positivity)).trans_le
      (Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_of_sub_pos (rowGap_pos (a-s)))))
  have m:b ≤ firstHalf s+firstHalf (a-s):=by
    rw [minimal];exact (Nat.log2_lt (by positivity:3^a≠0)).mpr pa
  omega

end CollatzLib.CycleShape

namespace CollatzLib.CycleShape
open Collatz

/-- Positive orbits return at every phase with the same halving count. -/
theorem rotated_hop_return {a n:ℕ} (ret:hopIter a n=n) (i:ℕ):
    hopIter a (hopIter i n)=hopIter i n ∧ hopTime a (hopIter i n)=hopTime a n:=by
  have a1:hopIter (a+i) n=hopIter (i+a) n:=congrArg (fun z=>hopIter z n) (Nat.add_comm a i)
  have a2:hopTime (a+i) n=hopTime (i+a) n:=congrArg (fun z=>hopTime z n) (Nat.add_comm a i)
  rw [(hop_chain a i n).1,(hop_chain i a n).1,ret] at a1
  rw [(hop_chain a i n).2,(hop_chain i a n).2,ret] at a2
  exact ⟨a1.symm,by omega⟩

theorem connected_proper_hop_lag {x y n a:ℕ} (xp:x∈oddHopOrbit n a) (yp:y∈oddHopOrbit n a)
    (neq:x≠y) (ret:hopIter a n=n):∃s,0< s ∧ s< a ∧ hopIter s x=y:=by
  obtain ⟨i,ii,rfl⟩:=Finset.mem_image.mp xp;obtain ⟨j,jj,rfl⟩:=Finset.mem_image.mp yp
  have ip:=Finset.mem_range.mp ii;have jp:=Finset.mem_range.mp jj
  by_cases lt:i ≤ j
  · refine ⟨j-i,?_,by omega,?_⟩
    · have ne:i≠j:=fun e=>neq (congrArg (fun k=>hopIter k n) e);omega
    · rw [←(hop_chain ..).1,Nat.add_sub_of_le lt]
  · refine ⟨a-i+j,by omega,by omega,?_⟩
    rw [←(hop_chain ..).1,show i+(a-i+j)=a+j by omega,(hop_chain a j n).1,ret]

/-- A temporally indecomposable full row permits no order inversions at
ANY height. It suffices that each split carries an extra ceiling bit.
No weighted prime or parity-randomness hypothesis is needed. -/
theorem indecomposable_row_lift_ordered {n k:ℕ} (ns:NewOdd n) (kp:0< k) (ret:iterate k n=n)
    (first:∀s,0< s → s< k → iterate s n≠n)
    (atom:∀s,0< s → s< oddSteps (trace k n) →
        firstHalf (oddSteps (trace k n))< firstHalf s+firstHalf (oddSteps (trace k n)-s)):
    LiftOrdered (oddHopOrbit n (oddSteps (trace k n))):=by
  let a:=oddSteps (trace k n);let b:=halves (trace k n)
  obtain ⟨ap,back,time,first'⟩:=first_raw_hops ns.1 kp ret first
  change hopIter a n=n at back;change hopTime a n=b at time
  have all'(x:ℕ)(hm:x∈oddHopOrbit n a):NewOdd x:=by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hm;exact ns.hopClosed i
  apply (order_or_inversion all').resolve_right
  rintro ⟨x,xm,y,ym,d,_,lo,hi⟩
  have ne:x≠y:=by
    have r:=Nat.mul_le_mul_right x (Nat.one_le_pow d 2 (by decide))
    intro e;rw [e] at r lo;omega
  obtain ⟨s,sp,sa,src⟩:=connected_proper_hop_lag xm ym ne back
  obtain ⟨i,_,orig⟩:=Finset.mem_image.mp xm
  have ⟨br,tm⟩:=rotated_hop_return back i;rw [orig] at br tm
  have pos:0< x:=by have o:=(all' x xm).1;omega
  rw [←src] at lo hi
  have m:b=firstHalf a:=primitive_single_exponent (by have o:=ns.1;omega) kp ret ns.2.1 first
  have split:=crossing_lag_no_carry pos sp sa br (tm.trans time) m lo hi
  have gap:=atom s sp sa;change firstHalf a< firstHalf s+firstHalf (a-s) at gap
  rw [←m] at gap;exact (ne_of_lt gap) split.2.symm

end CollatzLib.CycleShape
