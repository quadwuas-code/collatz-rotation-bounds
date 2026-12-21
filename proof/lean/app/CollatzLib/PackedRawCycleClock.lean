import CollatzLib.PackedFiniteCycle
namespace CollatzLib.CycleShape.Packed
open Collatz
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def rawOddCount : Nat → Nat → Nat
  | 0,_=>0
  | k+1,n=>pOdd n+rawOddCount k (step n)

private theorem raw_odd_add (s t n:Nat):
    rawOddCount (s+t) n=rawOddCount s n+rawOddCount t (iterate s n):=by
  induction s generalizing n with
  | zero=>simp [rawOddCount,iterate]
  | succ s ih =>
    rw [Nat.succ_add]
    simp only [rawOddCount,iterate,ih,Nat.add_assoc]

private theorem raw_step_add (s t n:Nat):iterate (s+t) n=iterate t (iterate s n):=by
  induction s generalizing n with
  | zero=>simp [iterate]
  | succ s ih=>rw [Nat.succ_add];exact ih (step n)

private theorem one_clock (n:Nat):
    iterate (1+pOdd n) n=scalarStep n ∧ rawOddCount (1+pOdd n) n=pOdd n:=by
  by_cases e:n%2=0
  · simp [pOdd,e,iterate,step,scalarStep,rawOddCount]
  · have ea:(3*n+1)%2=0:=by omega
    simp [pOdd,e,iterate,step,scalarStep,rawOddCount,ea]

theorem raw_counts_exact (t n:Nat):
    rawOddCount (t+pCount t n) n=pCount t n:=by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    have eq:(t+1)+pCount (t+1) n=(1+pOdd n)+(t+pCount t (scalarStep n)):=by
      simp only [pCount];omega
    rw [eq,raw_odd_add,(one_clock n).1,(one_clock n).2,ih]
    rfl

theorem full_tick_of_odd_end {k n:Nat}(endOdd:iterate k n%2=1):
    ∃t,t+pCount t n=k ∧ scalarIter t n=iterate k n:=by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    cases k with
    | zero=>exact ⟨0,rfl,rfl⟩
    | succ k =>
      by_cases e:n%2=0
      · have y:step n=scalarStep n:=by simp [e,step,scalarStep]
        obtain ⟨t,ks,ev⟩:=ih k (by omega) (n:=step n) endOdd
        refine ⟨t+1,?_ ,?_⟩
        · change t+1+(pOdd n+pCount t (scalarStep n))=k+1
          rw [show pOdd n=0 by simp [pOdd,e],←y]
          omega
        · change scalarIter t (scalarStep n)=iterate k (step n)
          rwa [←y]
      · have eo:(step n)%2=0:=by simp [step,e];omega
        cases k with
        | zero=>
          change step n%2=1 at endOdd
          omega
        | succ k=>
          have y:step (step n)=scalarStep n:=by rw [step,if_pos eo];simp [step,scalarStep,e]
          obtain ⟨t,ks,ev⟩:=ih k (by omega) (n:=step (step n)) endOdd
          refine ⟨t+1,?_ ,?_⟩
          · change t+1+(pOdd n+pCount t (scalarStep n))=k+1+1
            rw [show pOdd n=1 by simp [pOdd,e],←y]
            omega
          · change scalarIter t (scalarStep n)=iterate k (step (step n))
            rwa [←y]

private theorem pcount_add (s t n:Nat):
    pCount (s+t) n=pCount s n+pCount t (scalarIter s n):=by
  induction s generalizing n with
  | zero=>simp [pCount,scalarIter]
  | succ s ih =>
    rw [Nat.succ_add]
    simp only [pCount,scalarIter,ih,Nat.add_assoc]

private theorem rawtime_mono {s t n:Nat}(st:s<t):s+pCount s n<t+pCount t n:=by
  have p:=pcount_add s (t-s) n
  rw [Nat.add_sub_of_le (Nat.le_of_lt st)] at p
  omega

private theorem standard_follow (t x:Nat)(std:x=1∨x=2∨x=4):
    iterate t x=1∨iterate t x=2∨iterate t x=4:=by
  induction t generalizing x with
  | zero=>exact std
  | succ t ih =>
    apply ih (step x)
    rcases std with e|e|e <;> rw [e] <;> decide

private theorem pos_follow (t x:Nat)(pos:0<x):0<iterate t x:=by
  induction t generalizing x with
  | zero=>exact pos
  | succ t ih=>apply ih;unfold step;split <;> omega

private theorem period_mul_raw {k x:Nat}(eq:iterate k x=x)(t:Nat):iterate (t*k) x=x:=by
  induction t with
  | zero=>simp [iterate]
  | succ t ih=>rw [Nat.succ_mul,raw_step_add,ih,eq]

private theorem periodic_mod_raw {k n:Nat}(ret:iterate k n=n)(i:Nat):
    iterate i n=iterate (i%k) n:=by
  have decomp:=Nat.mod_add_div i k
  have commute:i=(i/k)*k+i%k:=by
    calc
      _=i%k+k*(i/k):=decomp.symm
      _=_:=by ac_rfl
  calc
    iterate i n=iterate ((i/k)*k+i%k) n:=congrArg (fun z=>iterate z n) commute
    _=iterate (i%k) (iterate ((i/k)*k) n):=raw_step_add _ _ _
    _=iterate (i%k) n:=by rw [period_mul_raw ret]

private theorem least_index (f:Nat→Nat) (k:Nat)(kp:0<k):
    ∃j,j<k ∧ ∀i,i<k → f j≤f i:=by
  induction k with
  | zero=>omega
  | succ k ih=>
    by_cases z:k=0
    · refine ⟨0,by omega,?_⟩
      intro i hi
      have e:i=0:=by omega
      rw [e];exact Nat.le_refl _
    · obtain ⟨j,jb,low⟩:=ih (by omega)
      by_cases e:f j≤f k
      · refine ⟨j,by omega,?_⟩
        intro i ib
        by_cases e0:i=k
        · rwa [e0]
        · exact low i (by omega)
      · refine ⟨k,by omega,?_⟩
        intro i ib
        by_cases e0:i=k
        · rw [e0];exact Nat.le_refl _
        · have ij:i<k:=by omega
          have ek:f k≤f j:=by omega
          exact Nat.le_trans ek (low i ij)

/-- Every positive nonstandard frozen cycle compresses to a genuinely
periodic shortcut path from its own minimum, with the SAME odd count.
No first-return assumption or period cutoff is used. -/
theorem frozen_to_short_min {k n:Nat}(kp:0<k)(np:0<n)(ret:iterate k n=n)
    (ns:¬(n=1∨n=2∨n=4)):
    ∃B x,0<B ∧ 0<x ∧ ¬(x=1∨x=2∨x=4) ∧ scalarIter B x=x ∧
      (∀j<B,x≤scalarIter j x) ∧ pCount B x=rawOddCount k n:=by
  obtain ⟨j,jb,bot⟩:=least_index (fun i=>iterate i n) k kp
  let x:=iterate j n
  have xp:0<x:=pos_follow j n np
  have rx:iterate k x=x:=by
    dsimp only [x];rw [←raw_step_add,Nat.add_comm j k,raw_step_add,ret]
  have back:iterate (k-j) x=n:=by rw [←raw_step_add,Nat.add_sub_of_le (Nat.le_of_lt jb),ret]
  have nostd:¬(x=1∨x=2∨x=4):=by
    intro s;have h:=standard_follow (k-j) x s;rw [back] at h;exact ns h
  have min_ (t:Nat):x≤iterate t x:=by
    have e:=bot ((j+t)%k) (Nat.mod_lt _ kp)
    rw [←periodic_mod_raw ret,raw_step_add] at e
    exact e
  have xo:x%2=1:=by
    have e:=min_ 1
    by_cases j:x%2=0
    · change x≤step x at e;rw [step,if_pos j] at e;omega
    · omega
  have oddEnd:iterate k x%2=1:=by rwa [rx]
  obtain ⟨B,eq,cl⟩:=full_tick_of_odd_end oddEnd
  have bp:0<B:=by
    by_cases z:B=0
    · simp [z,pCount] at eq;omega
    · omega
  have cr:pCount B x=rawOddCount k x:=by rw [←raw_counts_exact B x,eq]
  have shift:=congrArg (fun s=>rawOddCount s n) (Nat.add_comm j k)
  simp only [raw_odd_add,ret] at shift
  change rawOddCount j n+rawOddCount k x=rawOddCount k n+rawOddCount j n at shift
  refine ⟨B,x,bp,xp,nostd,cl.trans rx,?_,by omega⟩
  intro u ub
  rw [←raw_clock u x]
  exact min_ _
theorem frozen_to_short_min_clock {k n:Nat}(kp:0<k)(np:0<n)(ret:iterate k n=n)
    (ns:¬(n=1∨n=2∨n=4)):
    ∃B x,0<B ∧ 0<x ∧ ¬(x=1∨x=2∨x=4) ∧ scalarIter B x=x ∧
      (∀j<B,x≤scalarIter j x) ∧ pCount B x=rawOddCount k n ∧ B+rawOddCount k n=k:=by
  obtain ⟨j,jb,bot⟩:=least_index (fun i=>iterate i n) k kp
  let x:=iterate j n
  have xp:0<x:=pos_follow j n np
  have rx:iterate k x=x:=by
    dsimp only [x];rw [←raw_step_add,Nat.add_comm j k,raw_step_add,ret]
  have back:iterate (k-j) x=n:=by rw [←raw_step_add,Nat.add_sub_of_le (Nat.le_of_lt jb),ret]
  have nostd:¬(x=1∨x=2∨x=4):=by
    intro s;have h:=standard_follow (k-j) x s;rw [back] at h;exact ns h
  have min_ (t:Nat):x≤iterate t x:=by
    have e:=bot ((j+t)%k) (Nat.mod_lt _ kp)
    rw [←periodic_mod_raw ret,raw_step_add] at e
    exact e
  have xo:x%2=1:=by
    have e:=min_ 1
    by_cases j:x%2=0
    · change x≤step x at e;rw [step,if_pos j] at e;omega
    · omega
  have oddEnd:iterate k x%2=1:=by rwa [rx]
  obtain ⟨B,eq,cl⟩:=full_tick_of_odd_end oddEnd
  have bp:0<B:=by
    by_cases z:B=0
    · simp [z,pCount] at eq;omega
    · omega
  have cr:pCount B x=rawOddCount k x:=by rw [←raw_counts_exact B x,eq]
  have shift:=congrArg (fun s=>rawOddCount s n) (Nat.add_comm j k)
  simp only [raw_odd_add,ret] at shift
  change rawOddCount j n+rawOddCount k x=rawOddCount k n+rawOddCount j n at shift
  refine ⟨B,x,bp,xp,nostd,cl.trans rx,?_,by omega,by omega⟩
  intro u ub
  rw [←raw_clock u x]
  exact min_ _
end CollatzLib.CycleShape.Packed
