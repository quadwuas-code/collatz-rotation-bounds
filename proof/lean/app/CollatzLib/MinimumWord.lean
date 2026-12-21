import CollatzLib.MinClockLag
import CollatzLib.RecordLags
namespace CollatzLib.CycleShape.TurnSpread
open Collatz CollatzLib.BasinWordBarrier
set_option maxHeartbeats 1700000

noncomputable def oddWord : Nat→Nat→List Nat
| 0,_=>[]
| j+1,x=>(hopExp x-1)::oddWord j (hop x)

theorem oddWord_length (j x:Nat):(oddWord j x).length=j:=by
  induction j generalizing x with | zero=>rfl | succ j ih=>simp [oddWord,ih]

theorem oddWord_clock (j x:Nat)(o:x%2=1):clock (oddWord j x)=hopTime j x:=by
  induction j generalizing x with
  | zero=>rfl
  | succ j ih=>
    simp only [oddWord,clock,hopTime,ih _ (hop_factor x).2]
    rw [Nat.sub_add_cancel (hopExp_pos o)]

theorem oddWord_follows (j x:Nat)(o:x%2=1):Follows (oddWord j x) x (hopIter j x):=by
  induction j generalizing x with
  | zero=>exact .nil o
  | succ j ih=>
    refine .cons o ?_ (ih (hop x) (hop_factor x).2)
    rw [Nat.sub_add_cancel (hopExp_pos o)];exact (hop_factor x).1.symm

theorem oddWord_take {j a:Nat}(ja:j≤a)(x:Nat):(oddWord a x).take j=oddWord j x:=by
  induction j generalizing a x with
  | zero=>rfl
  | succ j ih=>
    cases a with
    | zero=>omega
    | succ a=>simp only [oddWord,List.take_succ_cons,ih (by omega:j≤a)]

theorem minimum_guard {a m:Nat}(ret:hopIter a m=m)(min_:∀j<a,m≤hopIter j m)
    (mp:0< m)(near:2^(hopTime a m)≤2*3^a)(j:Nat)(ja:j<a):2^(hopTime j m)≤2*3^j:=by
  let t:=a-j;let y:=hopIter j m
  have split:j+t=a:=by dsimp only [t];omega
  have back:hopIter t y=m:=by dsimp only [y];rw [←(hop_chain j t m).1,split,ret]
  have clocks:hopTime j m+hopTime t y=hopTime a m:=by dsimp only [y];rw [←(hop_chain j t m).2,split]
  have amp:=hop_strict_dilation (by dsimp [t];omega:0<t) y
  rw [back] at amp
  have good:3^t≤2^(hopTime t y):=by
    apply (Nat.mul_le_mul_right_iff mp).mp
    exact (Nat.mul_le_mul_left _ (min_ j ja)).trans amp.le
  apply (Nat.mul_le_mul_right_iff (Nat.pow_pos (by decide):0<(3:Nat)^t)).mp
  calc
    _ ≤ 2^(hopTime j m)*2^(hopTime t y):=Nat.mul_le_mul_left _ good
    _ = 2^(hopTime a m):=by rw [←Nat.pow_add,clocks]
    _ ≤ 2*3^a:=near
    _ = (2*3^j)*3^t:=by rw [←split,Nat.pow_add];ring

private theorem only_first {a e:Nat}(lower:3^a<2^e)(upper:2^e≤2*3^a):e=firstHalf a:=by
  have lo:firstHalf a≤e:=(Nat.log2_lt (by positivity:3^a≠0)).mpr lower
  by_contra! ne
  have b:=Nat.pow_le_pow_right (by decide:0<2) (by omega:firstHalf a+1≤e)
  have h:3^a<2^(firstHalf a):=Nat.lt_of_sub_pos (rowGap_pos a)
  rw [Nat.pow_succ] at b;omega

/-- Compare every lag at the *actual* minimum of an integral return. The
count and half-clock are genuine, not selected affine block parameters. -/
theorem minimum_lag {a m s:Nat}(odd:m%2=1)(ret:hopIter a m=m)(min_:∀j<a,m≤hopIter j m)
    (first:∀j,0<j→j<a→hopIter j m≠m)(near:2^(hopTime a m)≤2*3^a)(sp:0<s)(sa:s<a):
    let x:=hopIter (a-s) m
    let v:=oddWord s m;let w:=oddWord s x
    hopTime s m≤hopTime s x ∧
      (hopTime s m=hopTime s x→3*(x+hopIter s m-2*m)<2*overCount v w):=by
  let x:=hopIter (a-s) m
  have mp:0< m:=by omega
  have back:hopIter s x=m:=by dsimp only [x];rw [←(hop_chain (a-s) s m).1,Nat.sub_add_cancel sa.le,ret]
  have ox:x%2=1:=(hop_bridge (a-s) m odd).2.2.1
  have ux:=minimum_guard ret min_ mp near s sa
  have xm:m<x:=by
    have l:=min_ (a-s) (by omega);have n:=first (a-s) (by omega) (by omega);dsimp only [x];omega
  have ym:m<hopIter s m:=lt_of_le_of_ne (min_ s sa) (Ne.symm (first s sp sa))
  have eq:=hop_strict_dilation sp x;rw [back] at eq
  have low:3^s<2^(hopTime s x):=by
    apply (Nat.mul_lt_mul_right mp).mp
    exact (Nat.mul_le_mul_left _ xm.le).trans_lt eq
  have order:hopTime s m≤hopTime s x:=by
    by_contra! bad
    have b:=Nat.pow_le_pow_right (by decide:0<2) (show hopTime s x+1≤hopTime s m by omega)
    rw [Nat.pow_succ] at b;omega
  refine ⟨order,?_⟩
  intro same
  have inc:=oddWord_follows s x ox;rw [back] at inc
  apply min_tie_charge (oddWord s m) (oddWord s x) (by simp [oddWord_length])
    (by rw [oddWord_clock _ _ odd,oddWord_clock _ _ ox,same]) (oddWord_follows s m odd) inc mp xm ym
  intro j h;rw [oddWord_length] at h
  rw [oddWord_take h.le,oddWord_clock _ _ odd]
  exact minimum_guard ret min_ mp near j (by omega)

theorem primitive_raw_near {m k:Nat}(odd:m%2=1)(kp:0<k)(ret:iterate k m=m)
    (ns:¬Standard m)(first:∀s,0<s→s<k→iterate s m≠m):
    2^hopTime (oddSteps (trace k m)) m≤2*3^(oddSteps (trace k m)):=by
  have q:=first_raw_hops odd kp ret first
  rw [q.2.2.1,primitive_single_exponent (by omega) kp ret ns first]
  unfold firstHalf
  rw [Nat.pow_succ,Nat.mul_comm _ 2]
  exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by positivity))
end CollatzLib.CycleShape.TurnSpread
