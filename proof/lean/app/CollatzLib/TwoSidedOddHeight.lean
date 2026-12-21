import CollatzLib.BalancedValuations
namespace CollatzLib.CycleShape.ValuationDistance
open Collatz

private theorem mass_split (r t x y:Nat):mass (r+t) x y=mass r x y+mass t (hopIter r x) (hopIter r y):=by
  induction r generalizing x y with
  | zero=>simp [mass,hopIter]
  | succ r ih=>rw [Nat.succ_add];simp only [mass,hopIter,ih,Nat.add_assoc]
private theorem clock_le_mass (r x y:Nat):hopTime r y≤hopTime r x+mass r x y:=by
  induction r generalizing x y with
  | zero=>rfl
  | succ r ih=>have q:=ih (hop x) (hop y);rw [hopTime,hopTime,mass];omega

theorem ham_append (r t x y:Nat):oddHamming (r+t) x y=oddHamming r x y+oddHamming t (hopIter r x) (hopIter r y):=by
  induction r generalizing x y with
  | zero=>simp [oddHamming,hopIter]
  | succ r ih=>rw [Nat.succ_add];simp only [oddHamming,hopIter,ih,Nat.add_assoc]
theorem ham_symm (r x y:Nat):oddHamming r x y=oddHamming r y x:=by
  induction r generalizing x y with
  | zero=>rfl
  | succ r ih=>rw [oddHamming,oddHamming,ih];by_cases h:hopExp x=hopExp y <;> simp [h,eq_comm]

theorem complement_distance {a x k:Nat}(back:hopIter a x=x)(ka:k≤a):
    oddHamming a x (hopIter (a-k) x)=oddHamming a x (hopIter k x):=by
  let r:=a-k;let y:=hopIter k x;let z:=hopIter r x
  have kr:k+r=a:=Nat.add_sub_of_le ka
  have rk:r+k=a:=Nat.sub_add_cancel ka
  have yb:hopIter r y=x:=by dsimp only [y];rw [←(hop_chain ..).1,kr,back]
  have zb:hopIter k z=x:=by dsimp only [z];rw [←(hop_chain ..).1,rk,back]
  have lhs:=ham_append k r x z;rw [kr,zb] at lhs
  have rhs:=ham_append r k x y;rw [rk,yb] at rhs
  change oddHamming a x z=oddHamming a x y
  change oddHamming a x z=oddHamming k x z+oddHamming r y x at lhs
  change oddHamming a x y=oddHamming r x y+oddHamming k z x at rhs
  rw [lhs,rhs,ham_symm k x z,ham_symm r y x,Nat.add_comm]

/-- Looking in both directions halves the log-height toll for a chosen
proper rotation: the product of the two lag partners is controlled by
one, not two, copies of the entire positive variation. -/
theorem paired_lag_height {a b x k:Nat}(back:hopIter a x=x)(time:hopTime a x=b)(near:2^b≤2*3^a)
    (kp:0<k)(ka:k<a):
    let y:=hopIter k x;let z:=hopIter (a-k) x;y*z≤2^(mass a x y+1)*(x*x):=by
  let r:=a-k;let y:=hopIter k x;let z:=hopIter r x;let V:=mass a x y
  have kr:k+r=a:=Nat.add_sub_of_le ka.le
  have rk:r+k=a:=Nat.sub_add_cancel ka.le
  have rp:0<r:=by dsimp [r];omega
  have yb:hopIter r y=x:=by dsimp only [y];rw [←(hop_chain ..).1,kr,back]
  have zb:hopIter k z=x:=by dsimp only [z];rw [←(hop_chain ..).1,rk,back]
  let t:=hopTime k x;let u:=hopTime k z;let v:=hopTime r y
  have tv:t+v=b:=by rw [←time];exact (kr ▸ (hop_chain k r x).2.symm)
  have clock:hopTime r x+u=b:=by rw [←time];exact (rk ▸ (hop_chain r k x).2.symm)
  have p:=clock_le_mass r x y;have m:=mass_split r k x y;rw [rk] at m
  change v≤hopTime r x+mass r x y at p
  have cap:u+v≤b+V:=by dsimp only [V];omega
  have Y:=hop_strict_dilation rp y;rw [yb] at Y
  have Z:=hop_strict_dilation kp z;rw [zb] at Z
  have raw:=Nat.mul_le_mul Y.le Z.le
  have prod:3^r*3^k=3^a:=by rw [←Nat.pow_add,rk]
  have den:2^v*2^u≤2^b*2^V:=by rw [←Nat.pow_add,←Nat.pow_add,Nat.add_comm v u];exact Nat.pow_le_pow_right (by decide) cap
  change (3^r*y)*(3^k*z)≤(2^v*x)*(2^u*x) at raw
  have ext:=Nat.mul_le_mul_right (x*x) den
  have endc:=Nat.mul_le_mul_right (2^V*(x*x)) near
  apply (Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide:0<3) (n:=a))).mp
  change 3^a*(y*z)≤3^a*(2^(V+1)*(x*x))
  rw [Nat.pow_succ]
  calc 3^a*(y*z) = (3^r*y)*(3^k*z) := by rw [←prod];ring
       _ ≤ _ := raw
       _ ≤ (2^b*2^V)*(x*x) := by nlinarith only [ext]
       _ ≤ 3^a*(2^V*2*(x*x)) := by nlinarith only [endc]

theorem short_partner {a b x k:Nat}(back:hopIter a x=x)(time:hopTime a x=b)(near:2^b≤2*3^a)
    (kp:0<k)(ka:k<a):
    let y:=hopIter k x;let z:=hopIter (a-k) x;min y z ≤2^((mass a x y+2)/2)*x:=by
  let y:=hopIter k x;let z:=hopIter (a-k) x;let V:=mass a x y
  have prod:=paired_lag_height back time near kp ka
  change y*z≤2^(V+1)*(x*x) at prod
  have both: min y z*min y z≤y*z:=Nat.mul_le_mul (min_le_left ..) (min_le_right ..)
  have h:2^(V+1)≤(2^((V+2)/2))^2:=by rw [←Nat.pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
  have top:=Nat.mul_le_mul_right (x*x) h
  change min y z≤2^((V+2)/2)*x
  by_contra! far
  have bad:=Nat.mul_self_lt_mul_self far
  nlinarith only [bad,both,prod,top]
end CollatzLib.CycleShape.ValuationDistance
