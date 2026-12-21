import CollatzLib.MinimumWord
import CollatzLib.AllLagRate
namespace CollatzLib.CycleShape.ValuationDistance
open Collatz

noncomputable def mass:Nat→Nat→Nat→Nat
  | 0, _, _ => 0
  | n+1, x, y => (hopExp y-hopExp x)+mass n (hop x) (hop y)

noncomputable def oddHamming:Nat→Nat→Nat→Nat
  | 0, _, _ => 0
  | n+1, x, y => (if hopExp x=hopExp y then 0 else 1)+oddHamming n (hop x) (hop y)

private theorem mass_append (s t x y:Nat):mass (s+t) x y=mass s x y+
    mass t (hopIter s x) (hopIter s y):=by
  induction s generalizing x y with
  | zero=>simp [mass,hopIter]
  | succ s ih=>rw [Nat.succ_add];simp only [mass,hopIter,ih,Nat.add_assoc]

private theorem clock_cost (t x y:Nat):hopTime t y≤hopTime t x+mass t x y:=by
  induction t generalizing x y with
  | zero=>rfl
  | succ t ih=>have a:=ih (hop x) (hop y);simp only [hopTime,mass];omega

theorem odd_clock_wrap {a x:Nat}(back:hopIter a x=x)(i:Nat):hopIter (i%a) x=hopIter i x:=by
  calc
    _=hopIter (i%a) (hopIter ((i/a)*a) x):=by rw [(hop_mult_counts back _).1]
    _=hopIter (i/a*a+i%a) x:=(hop_chain ..).1.symm
    _=hopIter i x:=by rw [Nat.div_add_mod']

/-- The size of a lag partner is bounded by the mismatched valuation
mass, not the maximum height anywhere on the cycle. The count of unequal
positions alone must NOT be substituted for mass if valuations can grow. -/
theorem lag_height {a b k x:Nat}(ap:0<a)(xp:0<x)(back:hopIter a x=x)(time:hopTime a x=b)
    (kp:0<k)(kb:k<a)(near:2^b≤2*3^a):
    let y:=hopIter k x; y≤2^(mass a x y+1)*x:=by
  let y:=hopIter k x;let V:=mass a x y
  obtain ⟨i,ii,max_⟩:=Finset.exists_max_image (Finset.range a) (fun j=>hopIter j x) ⟨0,Finset.mem_range.mpr ap⟩
  let z:=hopIter i x
  have zp:0<z:=xp.trans_le (max_ 0 (Finset.mem_range.mpr ap))
  have il:=Finset.mem_range.mp ii
  have bound:hopIter k z≤z:=by
    have q:=max_ ((i+k)%a) (Finset.mem_range.mpr (Nat.mod_lt _ ap))
    rw [odd_clock_wrap back,(hop_chain ..).1] at q;exact q
  have above:3^k≤2^hopTime k z:=(Nat.mul_le_mul_right_iff zp).mp
    ((hop_strict_dilation kp z).le.trans (Nat.mul_le_mul_left _ bound))
  have mon:mass i x y≤V:=by
    have u:=mass_append i (a-i) x y;rw [Nat.add_sub_of_le il.le] at u
    dsimp only [V];omega
  have clock:hopTime k z≤hopTime k x+V:=by
    have com:=congrArg (fun j=>hopTime j x) (Nat.add_comm i k)
    change hopTime (i+k) x=hopTime (k+i) x at com
    rw [(hop_chain i k x).2,(hop_chain k i x).2] at com
    have co:=clock_cost i x y
    change hopTime i x+hopTime k z=hopTime k x+hopTime i y at com;omega
  have gain:3^k≤2^(hopTime k x)*2^V:=by rw [←Nat.pow_add];exact above.trans (Nat.pow_le_pow_right (by decide) clock)
  have tail:3^(a-k)*y≤2^hopTime (a-k) y*x:=by
    have d:=hop_strict_dilation (by omega:0<a-k) y
    dsimp only [y] at d;rw [←(hop_chain ..).1,Nat.add_sub_of_le kb.le,back] at d;exact d.le
  have add:= (hop_chain k (a-k) x).2;rw [Nat.add_sub_of_le kb.le,time] at add
  change b=hopTime k x+hopTime (a-k) y at add
  have full:2^(hopTime (a-k) y)*2^(hopTime k x)=2^b:=by rw [←pow_add];congr 1;omega
  have prod:3^(a-k)*3^k=3^a:=by rw [←pow_add,Nat.sub_add_cancel kb.le]
  have u:=Nat.mul_le_mul tail gain
  have cost:3^a*y≤2^b*2^V*x:=by rw [←prod,←full];nlinarith only [u]
  have nm:=Nat.mul_le_mul_right (2^V*x) near
  apply (Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide:0<3) (n:=a))).mp
  change 3^a*y≤3^a*(2^(V+1)*x)
  rw [pow_succ];nlinarith only [cost,nm]

/-- A cap E only on *positive jumps at unequal positions* suffices;
positions with equal large valuations cost nothing. -/
theorem mass_le_count {n x y E:Nat}
    (jump:∀i,i<n→hopExp (hopIter i y)≤hopExp (hopIter i x)+E):
    mass n x y≤oddHamming n x y*E:=by
  induction n generalizing x y with
  | zero=>simp [mass,oddHamming]
  | succ n ih=>
    have z:=jump 0 (by omega);change hopExp y≤hopExp x+E at z
    have tail:=ih (x:=hop x) (y:=hop y) (fun i il=>jump (i+1) (by omega))
    simp only [mass,oddHamming];by_cases eq:hopExp x=hopExp y
    · simp [eq,tail]
    · rw [if_neg eq,Nat.add_mul,Nat.one_mul];omega
end CollatzLib.CycleShape.ValuationDistance
