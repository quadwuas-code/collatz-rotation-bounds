import CollatzLib.PeriodicPacking
namespace CollatzLib.CycleShape
open Collatz

private theorem odd_factor (n : ℕ) (hp : 0<n) : ∃e z : ℕ,n=2^e*z ∧ z%2=1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases o : n%2=1
    · exact ⟨0,n,by simp,o⟩
    · have even : n%2=0:=by omega
      obtain ⟨e,z,eq,odd⟩:=ih (n/2) (by omega) (by omega)
      refine ⟨e+1,z,?_,odd⟩
      have d : n=2*(n/2):=by omega
      calc
        _ = 2*(n/2) := d
        _ = 2^(e+1)*z := by rw [eq,pow_succ];ring

noncomputable def hopExp (n : ℕ) := (odd_factor (3*n+1) (by omega)).choose
noncomputable def hop (n : ℕ) := (odd_factor (3*n+1) (by omega)).choose_spec.choose

theorem hop_factor (n : ℕ) : 3*n+1=2^hopExp n*hop n ∧ hop n%2=1 :=
  (odd_factor (3*n+1) (by omega)).choose_spec.choose_spec

theorem hopExp_pos {n : ℕ} (odd : n%2=1) : 0<hopExp n := by
  by_contra! bad
  obtain ⟨eq,h⟩:=hop_factor n
  rw [show hopExp n=0 by omega,pow_zero,one_mul] at eq
  omega

noncomputable def hopIter : ℕ→ℕ→ℕ
  | 0,n => n
  | r+1,n => hopIter r (hop n)
noncomputable def hopTime : ℕ→ℕ→ℕ
  | 0,_ => 0
  | r+1,n => hopExp n+hopTime r (hop n)

private theorem even_run (e z : ℕ) :
    shortIter e (2^e*z)=z ∧ shortCount e (2^e*z)=0 := by
  induction e with
  | zero => simp [shortIter,shortCount]
  | succ e ih =>
    let w:=2^e*z
    have eq : 2^(e+1)*z=2*w := by dsimp [w];rw [pow_succ];ring
    rw [eq];simpa [shortIter,shortCount,shortOdd,shortStep] using ih

theorem short_hop (n : ℕ) (odd : n%2=1) :
    shortIter (hopExp n) n=hop n ∧ shortCount (hopExp n) n=1 := by
  have ep:=hopExp_pos odd
  let e:=hopExp n-1
  have se : hopExp n=e+1 := by dsimp [e];omega
  have f:=(hop_factor n).1
  have step : shortStep n=2^e*hop n := by
    simp only [shortStep,show n%2≠0 by omega,ite_false]
    rw [f,se,pow_succ,show 2^e*2*hop n=2*(2^e*hop n) by ring,Nat.mul_div_cancel_left _ (by decide)]
  have h:=even_run e (hop n)
  rw [se];simp only [shortIter,shortCount,step,shortOdd,show n%2≠0 by omega,ite_false,h.1,h.2,add_zero,and_self]

theorem hop_bridge (r n : ℕ) (odd : n%2=1) :
    shortIter (hopTime r n) n=hopIter r n ∧ shortCount (hopTime r n) n=r ∧
    hopIter r n%2=1 ∧ r≤hopTime r n := by
  induction r generalizing n with
  | zero => simp [hopIter,hopTime,shortCount,shortIter,odd]
  | succ r ih =>
    obtain ⟨x,c,o,t⟩:=ih (hop n) (hop_factor n).2
    obtain ⟨it,co⟩:=short_hop n odd
    have ep:=hopExp_pos odd
    rw [hopTime,(short_add ..).1,(short_add ..).2,it,co,x,c,hopIter]
    exact ⟨rfl,by omega,o,by omega⟩

theorem shortCount_mono (n : ℕ) {s t : ℕ} (le : s≤t) : shortCount s n≤shortCount t n := by
  have e:=(short_add s (t-s) n).2;rw [Nat.add_sub_of_le le] at e;omega

theorem hopTime_char {r t n : ℕ} (odd : n%2=1) (small : shortCount t n≤r) :
    t≤hopTime r n := by
  by_contra! bad
  obtain ⟨i,c,o,_⟩:=hop_bridge r n odd
  have a:=shortCount_mono n (Nat.succ_le_of_lt bad)
  rw [(short_add (hopTime r n) 1 n).2,c,i] at a
  have one : shortCount 1 (hopIter r n)=1 := by simp [shortCount,shortOdd,o]
  rw [one] at a;omega

theorem hopTime_at_odd {n t : ℕ} (odd : n%2=1) (endOdd : shortIter t n%2=1) :
    hopTime (shortCount t n) n=t := by
  let r:=shortCount t n
  have lo:=hopTime_char odd (le_refl (shortCount t n))
  change t≤hopTime r n at lo
  apply Nat.le_antisymm _ lo
  by_contra! bad
  have up:=shortCount_mono n (Nat.succ_le_of_lt bad)
  have c:=(hop_bridge r n odd).2.1
  have one : shortCount 1 (shortIter t n)=1 := by simp [shortCount,shortOdd,endOdd]
  rw [(short_add t 1 n).2,one,c] at up
  change r+1≤r at up;omega

private theorem hop_add (s t n : ℕ) : hopIter (s+t) n=hopIter t (hopIter s n) := by
  induction s generalizing n with
  | zero => simp [hopIter]
  | succ s ih => rw [Nat.succ_add,hopIter,hopIter];exact ih (hop n)

private theorem hop_mul {x j : ℕ} (ret : hopIter j x=x) (d : ℕ) : hopIter (d*j) x=x := by
  induction d with
  | zero => simp [hopIter]
  | succ d ih => rw [Nat.succ_mul,hop_add,ih,ret]

theorem hop_period {x : ℕ} (p : ShortPeriodic x) (odd : x%2=1) :
    ∃j,0<j ∧ hopIter j x=x := by
  obtain ⟨k,kp,ret⟩:=p
  let j:=shortCount k x
  have pos:=shortCount_mono x (show 1≤k by omega)
  have one:shortCount 1 x=1 := by simp [shortCount,shortOdd,odd]
  rw [one] at pos
  have e:=hopTime_at_odd odd (by rw [ret];exact odd)
  have bridge:=(hop_bridge j x odd).1;rw [show hopTime j x=k from e,ret] at bridge
  exact ⟨j,pos,bridge.symm⟩

theorem hop_inj_periodic {x y : ℕ} (px:ShortPeriodic x) (py:ShortPeriodic y)
    (ox:x%2=1) (oy:y%2=1) {r : ℕ} (eq : hopIter r x=hopIter r y) : x=y := by
  obtain ⟨p,hp,ep⟩:=hop_period px ox;obtain ⟨q,hq,eq'⟩:=hop_period py oy
  let K:=r*(p*q)
  have big : r≤K:=Nat.le_mul_of_pos_right _ (Nat.mul_pos hp hq)
  have X : hopIter K x=x := by rw [show K=(r*q)*p by dsimp [K];ring,hop_mul ep]
  have Y : hopIter K y=y := by rw [show K=(r*p)*q by dsimp [K];ring,hop_mul eq']
  have h:=congrArg (hopIter (K-r)) eq
  change hopIter (K-r) (hopIter r x)=hopIter (K-r) (hopIter r y) at h
  rwa [←hop_add,←hop_add,Nat.add_sub_of_le big,X,Y] at h

theorem hop_height (r n : ℕ) (odd : n%2=1) :
    2^r*2^hopTime r n*(hopIter r n+1) ≤2^r*3^r*n+3^r*2^hopTime r n := by
  induction r generalizing n with
  | zero => simp [hopIter,hopTime]
  | succ r ih =>
    let e:=hopExp n
    let z:=hop n
    let t:=hopTime r z
    let w:=hopIter r z
    have h:=ih z (hop_factor n).2
    change 2^r*2^t*(w+1)≤2^r*3^r*z+3^r*2^t at h
    have time : r+1≤e+t := by have ep:=hopExp_pos odd;have tail:=(hop_bridge r z (hop_factor n).2).2.2.2;omega
    have power:=Nat.pow_le_pow_right (by decide : 0<2) time
    have fac : 3*n+1=2^e*z:=(hop_factor n).1
    have lift:=Nat.mul_le_mul_left (2*2^e) h
    have gain:=Nat.mul_le_mul_left (3^r) power
    rw [pow_succ,pow_add] at gain
    change 2^(r+1)*2^(e+t)*(w+1)≤2^(r+1)*3^(r+1)*n+3^(r+1)*2^(e+t)
    rw [pow_succ,pow_succ,pow_add]
    nlinarith only [lift,gain,congrArg (fun z=>(2^r*3^r*2)*z) fac]
end CollatzLib.CycleShape
