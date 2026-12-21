import CollatzLib.InvariantShell
namespace CollatzLib.CycleShape
open Collatz

/-- Strict preservation of the numerical order between powers-of-two
lifts of odd members by the homogeneous extension of the odd step. -/
def LiftOrdered (S : Finset ℕ) := ∀x∈S,∀y∈S,∀i j : ℕ,
  2^i*x < 2^j*y → 2^i*(3*x+1) < 2^j*(3*y+1)

noncomputable def liftAt (r x : ℕ) := 2^hopTime r x*hopIter r x

theorem odd_lift_exp {u v i j : ℕ} (ou:u%2=1) (ov:v%2=1) (e:2^i*u=2^j*v) : i=j := by
  by_contra! ne
  have even {p q r z:ℕ} (lt:p<q) (f:2^p*r=2^q*z) (o:r%2=1) : False := by
    obtain ⟨k,kv⟩:=Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
    rw [kv,pow_add,pow_succ] at f
    have ed:r=2*(2^k*z) := by
      apply Nat.mul_left_cancel (Nat.two_pow_pos p)
      nlinarith only [f]
    omega
  rcases lt_or_gt_of_ne ne with a|a
  · exact even a e ou
  · exact even a e.symm ov

theorem hop_chain (s t x : ℕ) :
    hopIter (s+t) x=hopIter t (hopIter s x) ∧
    hopTime (s+t) x=hopTime s x+hopTime t (hopIter s x) := by
  induction s generalizing x with
  | zero => simp [hopIter,hopTime]
  | succ s ih =>
    rw [Nat.succ_add];simp only [hopIter,hopTime,(ih (hop x)).1,(ih (hop x)).2,Nat.add_assoc,and_self]

theorem lift_chain (s t x : ℕ) : liftAt (s+t) x=2^hopTime s x*liftAt t (hopIter s x) := by
  unfold liftAt;rw [(hop_chain ..).1,(hop_chain ..).2,pow_add];ring

theorem hop_mult_counts {a x : ℕ} (ret:hopIter a x=x) (u:ℕ) :
    hopIter (u*a) x=x ∧ hopTime (u*a) x=u*hopTime a x := by
  induction u with
  | zero => simp [hopIter,hopTime]
  | succ u ih => rw [Nat.succ_mul,(hop_chain ..).1,(hop_chain ..).2,ih.1,ih.2,Nat.succ_mul];exact ⟨ret,rfl⟩

theorem lift_iter_order {S : Finset ℕ} (cl:HopClosed S) (ord:LiftOrdered S)
    {x y : ℕ} (xs:x∈S) (ys:y∈S) {i j : ℕ} (low:2^i*x < 2^j*y) (r : ℕ) :
    2^i*liftAt r x < 2^j*liftAt r y := by
  induction r generalizing x y i j with
  | zero => simpa [liftAt,hopIter,hopTime] using low
  | succ r ih =>
    have u:=ord x xs y ys i j low
    rw [(hop_factor x).1,(hop_factor y).1,←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,←pow_add] at u
    have v:=ih (cl x xs 1) (cl y ys 1) u
    change 2^(i+hopExp x)*liftAt r (hop x) < 2^(j+hopExp y)*liftAt r (hop y) at v
    rw [pow_add,pow_add] at v
    unfold liftAt at *
    simp only [hopIter,hopTime,pow_add]
    nlinarith only [v]

private theorem lift_power_lt {S : Finset ℕ} (cl:HopClosed S) (ord:LiftOrdered S)
    {x : ℕ} (xs:x∈S) {s t : ℕ} (lt:liftAt s x < 2^t*x) (u:ℕ) (up:0<u) :
    liftAt (u*s) x < 2^(u*t)*x := by
  cases u with
  | zero => omega
  | succ u =>
    induction u with
    | zero => simpa using lt
    | succ u ih =>
      have lower:=ih (by omega)
      change 2^hopTime ((u+1)*s) x*hopIter ((u+1)*s) x < 2^((u+1)*t)*x at lower
      have v:=lift_iter_order cl ord (cl x xs ((u+1)*s)) xs lower s
      have w:=Nat.mul_lt_mul_of_pos_left lt (Nat.two_pow_pos ((u+1)*t))
      rw [←lift_chain] at v
      rw [Nat.succ_mul (u+1) s,Nat.succ_mul (u+1) t,pow_add]
      nlinarith only [v,w]

private theorem lift_power_gt {S : Finset ℕ} (cl:HopClosed S) (ord:LiftOrdered S)
    {x : ℕ} (xs:x∈S) {s t : ℕ} (lt:2^t*x < liftAt s x) (u:ℕ) (up:0<u) :
    2^(u*t)*x < liftAt (u*s) x := by
  cases u with
  | zero => omega
  | succ u =>
    induction u with
    | zero => simpa using lt
    | succ u ih =>
      have lower:=ih (by omega)
      change 2^((u+1)*t)*x < 2^hopTime ((u+1)*s) x*hopIter ((u+1)*s) x at lower
      have v:=lift_iter_order cl ord xs (cl x xs ((u+1)*s)) lower s
      have w:=Nat.mul_lt_mul_of_pos_left lt (Nat.two_pow_pos ((u+1)*t))
      rw [←lift_chain] at v
      rw [Nat.succ_mul (u+1) s,Nat.succ_mul (u+1) t,pow_add]
      nlinarith only [v,w]

/-- Ordered lifts give exact comparisons, not just an average drift.
Raising two competing commuting maps to the a-th iterate tests them
against the pure doubling map exactly. -/
theorem rigid_lift_compare {S : Finset ℕ} (cl:HopClosed S) (ord:LiftOrdered S)
    {x a:ℕ} (xs:x∈S) (ap:0<a) (ret:hopIter a x=x) (s t:ℕ) :
    (liftAt s x < 2^t*x ↔ hopTime a x*s < a*t) ∧
    (liftAt s x = 2^t*x ↔ hopTime a x*s = a*t) := by
  let b:=hopTime a x
  have full:liftAt (a*s) x=2^(b*s)*x := by
    unfold liftAt;rw [Nat.mul_comm a s,(hop_mult_counts ret s).1,(hop_mult_counts ret s).2,Nat.mul_comm s]
  have l (h:liftAt s x < 2^t*x) : b*s < a*t := by
    have e:=lift_power_lt cl ord xs h a ap;rw [full] at e
    by_contra! bad
    exact (not_lt_of_ge (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<2) bad))) e
  have g (h:2^t*x < liftAt s x) : a*t < b*s := by
    have e:=lift_power_gt cl ord xs h a ap;rw [full] at e
    by_contra! bad
    exact (not_lt_of_ge (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<2) bad))) e
  have eq (h:liftAt s x=2^t*x) : b*s=a*t := by
    have same : hopTime s x=t ∧ hopIter s x=x := by
      have odd:x%2=1 := by
        rw [←ret];cases a with
        | zero => omega
        | succ a => exact (hop_bridge a (hop x) (hop_factor x).2).2.2.1
      have od:hopIter s x%2=1:=(hop_bridge s x odd).2.2.1
      have d:=odd_lift_exp od odd h
      have rr:=h;change 2^hopTime s x*hopIter s x=2^t*x at rr
      rw [d] at rr;exact ⟨d,Nat.mul_left_cancel (Nat.two_pow_pos _) rr⟩
    have e:hopTime (a*s) x=a*t := by rw [(hop_mult_counts same.2 a).2,same.1]
    rw [Nat.mul_comm a s,(hop_mult_counts ret s).2] at e
    change hopTime a x*s=a*t;simpa only [Nat.mul_comm s (hopTime a x)] using e
  constructor
  · refine ⟨l,?_⟩;intro sl;rcases lt_trichotomy (liftAt s x) (2^t*x) with v|v|v
    · exact v
    · have f:=eq v;change b*s<a*t at sl;omega
    · have f:=g v;change b*s<a*t at sl;omega
  · refine ⟨eq,?_⟩;intro sl;rcases lt_trichotomy (liftAt s x) (2^t*x) with v|v|v
    · have f:=l v;change b*s=a*t at sl;omega
    · exact v
    · have f:=g v;change b*s=a*t at sl;omega


/-- The only way two dyadic lifts can exchange order is a larger odd
member immediately above a power-of-two multiple of a smaller one.
Equality of image lifts cannot occur on periodic sources. -/
theorem order_or_inversion {S : Finset ℕ} (ns:∀u∈S,NewOdd u) :
    LiftOrdered S ∨ ∃x∈S,∃y∈S,∃d,3≤d ∧ 2^d*x<y ∧ 3*y+1<2^d*(3*x+1) := by
  classical
  by_cases ok:LiftOrdered S
  · exact Or.inl ok
  right;unfold LiftOrdered at ok;push_neg at ok
  obtain ⟨x,xs,y,ys,i,j,src,dst⟩:=ok
  have ji : j < i := by
    by_contra! le
    have he:=Nat.pow_le_pow_right (by decide : 0<2) le
    nlinarith only [src,dst,he]
  let d:=i-j
  have ie:i=j+d:=by dsimp [d];omega
  rw [ie,pow_add] at src dst
  have lo:2^d*x<y:=by
    apply (Nat.mul_lt_mul_left (Nat.two_pow_pos j)).mp
    simpa only [Nat.mul_assoc] using src
  have hi:3*y+1≤2^d*(3*x+1):=by
    apply (Nat.mul_le_mul_left_iff (Nat.two_pow_pos j)).mp
    simpa only [Nat.mul_assoc] using dst
  have strict:3*y+1<2^d*(3*x+1):=by
    refine lt_of_le_of_ne hi ?_;intro eq
    rw [(hop_factor x).1,(hop_factor y).1,←Nat.mul_assoc,←pow_add] at eq
    have ex:=odd_lift_exp (hop_factor y).2 (hop_factor x).2 eq
    rw [←ex] at eq
    have same:=Nat.mul_left_cancel (Nat.two_pow_pos _) eq
    have xy: y=x:=hop_inj_periodic (ns y ys).periodic (ns x xs).periodic (ns y ys).1
      (ns x xs).1 (r:=1) same
    have p:1≤2^d:=Nat.one_le_pow _ _ (by decide)
    have big:=Nat.mul_le_mul_right x p;rw [xy] at lo;omega
  have bound:3≤d:=by
    by_contra! bad
    have p:2^d ≤ 4:=Nat.pow_le_pow_right (by decide) (show d≤2 by omega)
    nlinarith only [lo,strict,p]
  exact ⟨x,xs,y,ys,d,bound,lo,strict⟩

/-- On an order-preserving first-return orbit there is no common
nontrivial multiplier in its odd/halving counts. -/
theorem ordered_primitive_counts {S : Finset ℕ} (cl:HopClosed S) (ord:LiftOrdered S)
    {n a:ℕ} (xs:n∈S) (odd:n%2=1) (ap:0<a) (ret:hopIter a n=n)
    (first:∀s,0<s → s<a → hopIter s n≠n)
    {A B g:ℕ} (shape:a=A*g) (time:hopTime a n=B*g) : g≤1 := by
  by_contra! large
  have pos : 0 < A := by
    by_contra! z
    have e : A=0 := by omega
    rw [e,zero_mul] at shape;omega
  have small:A<a:=by rw [shape];nlinarith only [Nat.mul_le_mul_left A large,pos]
  have cmp:liftAt A n=2^B*n:=(rigid_lift_compare cl ord xs ap ret A B).2.mpr
     (by rw [time,shape];ring)
  change 2^hopTime A n*hopIter A n=2^B*n at cmp
  have ex:=odd_lift_exp (hop_bridge A n odd).2.2.1 odd cmp
  rw [ex] at cmp
  exact first A pos small (Nat.mul_left_cancel (Nat.two_pow_pos _) cmp)

noncomputable def oddHopOrbit (n a : ℕ) : Finset ℕ :=
  (Finset.range a).image fun s=>hopIter s n

theorem oddHopOrbit_closed {n a : ℕ} (ap:0<a) (ret:hopIter a n=n) :
    n∈oddHopOrbit n a ∧ HopClosed (oddHopOrbit n a) := by
  have mem (s:ℕ):hopIter s n∈oddHopOrbit n a := by
    have de:s/a*a+s%a=s:=by rw [Nat.mul_comm (s/a),Nat.add_comm,Nat.mod_add_div]
    have eq:hopIter s n=hopIter (s%a) n:=by
      calc
        _=hopIter (s/a*a+s%a) n := congrArg (fun z=>hopIter z n) de.symm
        _=_ := by rw [(hop_chain ..).1,(hop_mult_counts ret (s/a)).1]
    rw [eq];exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr (Nat.mod_lt _ ap),rfl⟩
  refine ⟨mem 0,?_⟩
  intro y ys t;obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp ys
  rw [←(hop_chain ..).1];exact mem _



theorem compress_count_odd_end : ∀ (k n : ℕ), iterate k n%2=1 →
    shortCount (halves (trace k n)) n=oddSteps (trace k n)
  | 0,_,_ => rfl
  | k+1,n,arr => by
    by_cases ev:n%2=0
    · have e:shortStep n=step n:=by simp [shortStep,step,ev]
      simpa only [trace,ev,ite_true,halves,oddSteps,shortCount,shortOdd,zero_add,e]
        using compress_count_odd_end k (step n) arr
    · have h:step n%2=0:=by simp [step,ev];omega
      have e:shortStep n=step (step n):=by rw [step,if_pos h];simp [shortStep,step,ev]
      cases k with
      | zero => change step n%2=1 at arr;omega
      | succ k =>
        simp only [trace,ev,ite_false,h,ite_true,halves,oddSteps,shortCount,shortOdd,e]
        rw [compress_count_odd_end k (step (step n)) arr,Nat.add_comm]

theorem raw_short_exact (t n : ℕ) : iterate (t+shortCount t n) n=shortIter t n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    have stepEq:iterate (1+shortOdd n) n=shortStep n := by
      by_cases ev:n%2=0
      · simp [shortOdd,shortStep,iterate,step,ev]
      · have h:step n%2=0:=by simp [step,ev];omega
        simp only [shortOdd,ev,ite_false];change step (step n)=shortStep n
        rw [step,if_pos h];simp [step,shortStep,ev]
    rw [shortCount,show t+1+(shortOdd n+shortCount t (shortStep n))=
        1+shortOdd n+(t+shortCount t (shortStep n)) by omega,iter_add,stepEq,ih];rfl

theorem first_raw_hops {n k : ℕ} (odd:n%2=1) (kp:0<k) (ret:iterate k n=n)
    (first:∀s,0<s → s<k → iterate s n≠n) :
    let a:=oddSteps (trace k n)
    let b:=halves (trace k n)
    0<a ∧ hopIter a n=n ∧ hopTime a n=b ∧ ∀s,0<s → s<a → hopIter s n≠n := by
  let a:=oddSteps (trace k n)
  let b:=halves (trace k n)
  have r:shortIter b n=n:=(compress_odd_end k n (by rw [ret];exact odd)).trans ret
  have c:shortCount b n=a:=compress_count_odd_end k n (by rw [ret];exact odd)
  have t:hopTime a n=b:=by rw [←c];exact hopTime_at_odd odd (by rw [r];exact odd)
  have ap:0<a:=cycle_has_odd (by omega) kp ret
  have e:hopIter a n=n:=by rw [←(hop_bridge a n odd).1,t,r]
  refine ⟨ap,e,t,?_⟩
  intro s sp sa sr
  have tim:hopTime s n ≤ b := by
    by_contra! bad
    have v:=shortCount_mono n bad.le
    rw [(hop_bridge s n odd).2.1,c] at v;omega
  have raw:=raw_short_exact (hopTime s n) n
  rw [(hop_bridge s n odd).1,(hop_bridge s n odd).2.1,sr] at raw
  have ck:a+b=k:=count_length k n
  exact first _ (by omega) (by omega) raw


theorem hop_of_factor {x y e:ℕ} (oy:y%2=1) (eq:3*x+1=2^e*y) : hop x=y := by
  have same:=(hop_factor x).1.symm.trans eq
  rw [odd_lift_exp (hop_factor x).2 oy same] at same
  exact Nat.mul_left_cancel (Nat.two_pow_pos _) same

/-- A first-return cycle with nonprimitive counts forces a near-dyadic
collision within its actual odd orbit. The two points are not chosen from
an ambient set of unrelated periodic points. -/
theorem count_multiplier_inversion {n k A B g : ℕ} (ns:NewOdd n) (kp:0<k) (ret:iterate k n=n)
    (first:∀s,0<s → s<k → iterate s n≠n)
    (odd:oddSteps (trace k n)=A*g) (hal:halves (trace k n)=B*g) (mult:1<g) :
    ∃i<oddSteps (trace k n),∃j<oddSteps (trace k n),∃d,3≤d ∧
      2^d*hopIter i n<hopIter j n ∧ 3*hopIter j n+1<2^d*(3*hopIter i n+1) := by
  let a:=oddSteps (trace k n)
  obtain ⟨ap,r,t,first'⟩:=first_raw_hops ns.1 kp ret first
  change 0<a at ap
  change hopIter a n=n at r
  obtain ⟨mem,cl⟩:=oddHopOrbit_closed ap r
  have all' (x:ℕ) (xs:x∈oddHopOrbit n a) : NewOdd x := by
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp xs;exact ns.hopClosed i
  rcases order_or_inversion all' with good|bad
  · have small:=ordered_primitive_counts cl good mem ns.1 ap r first' odd (t.trans hal);omega
  · obtain ⟨x,xs,y,ys,d,dp,lo,hi⟩:=bad
    obtain ⟨i,ip,rfl⟩:=Finset.mem_image.mp xs;obtain ⟨j,jp,rfl⟩:=Finset.mem_image.mp ys
    exact ⟨i,Finset.mem_range.mp ip,j,Finset.mem_range.mp jp,d,dp,lo,hi⟩

/-- At the first possible inversion exponent the larger odd is exactly
8x+1. Its next two odd members are 6x+1 and 9x+2, improving the
minimum-to-maximum spread obstruction from eight to nine. -/
theorem inversion_spread_nine {S : Finset ℕ} (ns:∀u∈S,NewOdd u) (cl:HopClosed S)
    (bad:¬LiftOrdered S) : ∃x∈S,∃y∈S,9*x<y := by
  obtain ⟨x,xs,y,ys,d,dp,lo,hi⟩:=(order_or_inversion ns).resolve_left bad
  by_cases eq:d=3
  · subst d
    have oy:=(ns y ys).1
    norm_num at lo hi
    have yv:y=8*x+1:=by omega
    have h1:hop y=6*x+1:=hop_of_factor (by omega) (e:=2) (by rw [yv];ring)
    have h2:hop (hop y)=9*x+2:=hop_of_factor (by have ox:=(ns x xs).1;omega) (e:=1)
      (by rw [h1];ring)
    have m:=cl y ys 2
    change hop (hop y)∈S at m
    exact ⟨x,xs,_,m,by omega⟩
  · have p:16≤2^d:=Nat.pow_le_pow_right (by decide : 0<2) (show 4≤d by omega)
    have b:=Nat.mul_le_mul_right x p
    exact ⟨x,xs,y,ys,by omega⟩

/-- Width below four times the anchor leaves only a single Boolean
choice per site in the dyadic prefix schedule. -/
theorem ordered_two_band_profile {S : Finset ℕ} (cl:HopClosed S) (ord:LiftOrdered S)
    {m a : ℕ} (ms:m∈S) (ap:0<a) (ret:hopIter a m=m)
    (width:∀x∈S,m≤x ∧ x<4*m) (s : ℕ) :
    hopTime a m*s/a=hopTime s m ∨ hopTime a m*s/a=hopTime s m+1 := by
  let h:=hopTime s m
  let b:=hopTime a m
  have ⟨lo,hi⟩:=width _ (cl m ms s)
  have bottom:¬liftAt s m<2^h*m:=not_lt_of_ge (Nat.mul_le_mul_left _ lo)
  have top:liftAt s m<2^(h+2)*m:=by
    unfold liftAt;rw [pow_add];have small:=Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos h)
    change 2^h*hopIter s m<_ ;nlinarith only [small]
  have left:a*h≤b*s:=by
    have q:=(rigid_lift_compare cl ord ms ap ret s h).1
    exact le_of_not_gt (fun z=>bottom (q.mpr z))
  have right:b*s<a*(h+2):=(rigid_lift_compare cl ord ms ap ret s (h+2)).1.mp top
  have l:h≤b*s/a:=(Nat.le_div_iff_mul_le ap).mpr (by simpa [Nat.mul_comm] using left)
  have r:b*s/a<h+2:=(Nat.div_lt_iff_lt_mul ap).mpr (by simpa [Nat.mul_comm] using right)
  change b*s/a=h ∨ b*s/a=h+1;omega

end CollatzLib.CycleShape
