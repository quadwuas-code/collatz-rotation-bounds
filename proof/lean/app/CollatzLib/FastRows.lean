import CollatzLib.LinearCap
namespace CollatzLib.CycleShape
open Collatz

def bitOdd (x : ℕ) := if x%2=0 then 0 else 1
def bitHalf (x : ℕ) := if x%2=0 then 1 else 0
def countDen (a b : ℕ) := a/(a.gcd b)

private theorem counts_step (j x : ℕ) :
    oddSteps (trace (j+1) x)=bitOdd x+oddSteps (trace j (step x)) ∧
      halves (trace (j+1) x)=bitHalf x+halves (trace j (step x)) := by
  by_cases e:x%2=0 <;> simp [trace,bitOdd,bitHalf,e,oddSteps,halves,Nat.add_comm]

/-- Check a candidate minimum, returning immediately on first strict
descent or first return. Counts and state advance once, not from scratch. -/
def scanMinimum (A n : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | f+1,x,a,b =>
    let y:=step x
    let o:=a+bitOdd x
    let h:=b+bitHalf x
    if y=n then decide (countDen o h=A)
    else if y<n then false else scanMinimum A n f y o h

theorem scan_sound {A n f x a b : ℕ} (yes : scanMinimum A n f x a b=true) :
    ∃j,0<j ∧ j≤f ∧ iterate j x=n ∧
      countDen (a+oddSteps (trace j x)) (b+halves (trace j x))=A := by
  induction f generalizing x a b with
  | zero => contradiction
  | succ f ih =>
    rw [scanMinimum] at yes
    try dsimp only at yes
    by_cases hit : step x=n
    · rw [if_pos hit] at yes
      refine ⟨1,by omega,by omega,hit,?_⟩
      have ⟨hh,he⟩:=counts_step 0 x
      change oddSteps (trace 1 x)=bitOdd x+0 at hh
      change halves (trace 1 x)=bitHalf x+0 at he
      simp only [add_zero] at hh he
      rw [hh,he];exact of_decide_eq_true yes
    · rw [if_neg hit] at yes
      split at yes
      · contradiction
      · obtain ⟨j,jp,jf,endv,den⟩:=ih yes
        obtain ⟨oo,bb⟩:=counts_step j x
        refine ⟨j+1,by omega,by omega,endv,?_⟩
        simpa only [oo,bb,Nat.add_assoc] using den

theorem scan_hit {A n x a b j f : ℕ} (jp : 0<j) (cap : j≤f) (endv : iterate j x=n)
    (earlier : ∀i, 0< i → i<j → n< iterate i x)
    (den : countDen (a+oddSteps (trace j x)) (b+halves (trace j x))=A) :
    scanMinimum A n f x a b=true := by
  induction j generalizing f x a b with
  | zero => omega
  | succ j ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [scanMinimum]
      obtain ⟨oo,bb⟩:=counts_step j x
      by_cases z : j=0
      · subst j
        change step x=n at endv
        change oddSteps (trace 1 x)=bitOdd x+0 at oo
        change halves (trace 1 x)=bitHalf x+0 at bb
        simp only [add_zero] at oo bb
        rw [oo,bb] at den
        simp only [endv,ite_true,decide_eq_true_eq];exact den
      · have pr : n<step x := earlier 1 (by decide) (by omega)
        simp only [show step x≠n by omega,ite_false,show ¬step x<n by omega]
        apply ih (by omega) (by omega) endv
        · intro i p h;exact earlier (i+1) (by omega) (by omega)
        · rw [oo,bb] at den
          simpa only [Nat.add_assoc] using den

def strongPeriodCap (A : ℕ) := min (periodCap A) (3*(A*linearMultCap A))

def fastRow (A : ℕ) : Bool := (List.range (anchorCut A+1)).any fun n =>
  decide (4<n) && scanMinimum A n (strongPeriodCap A) n 0 0

theorem row_of_first_return {A B n k g : ℕ} (hn : 0<n) (hk : 0<k) (ret : iterate k n=n)
    (ns : ¬Standard n) (first : ∀s,0<s → s<k → iterate s n≠n)
    (oa : oddSteps (trace k n)=A*g) (he : halves (trace k n)=B*g) (reduced : reducedOdd (trace k n)=A) :
    fastRow A=true := by
  obtain ⟨i,im,small⟩:=Finset.exists_min_image (Finset.range k) (fun t=>iterate t n) ⟨0,Finset.mem_range.mpr hk⟩
  let m:=iterate i n
  have ik:=Finset.mem_range.mp im
  have min0 (j : ℕ) (hj : j<k) : m≤ iterate j n := small j (Finset.mem_range.mpr hj)
  have cyc : iterate k m=m := by dsimp [m];rw [←iter_add,Nat.add_comm,iter_add,ret]
  have back : iterate (k-i) m=n := by dsimp [m];rw [←iter_add,Nat.add_sub_of_le ik.le,ret]
  have low (s : ℕ) (sp:0<s) (sk:s<k) : m< iterate s m := by
    have ne : iterate s m≠m := by
      intro h;apply first s sp sk
      have e:=congrArg (iterate (k-i)) h
      change iterate (k-i) (iterate s m)=iterate (k-i) m at e
      rwa [←iter_add,Nat.add_comm s,iter_add,back] at e
    have lem : m≤ iterate s m := by
      dsimp only [m];rw [←iter_add]
      by_cases early : i+s<k
      · exact min0 _ early
      · rw [←show k+(i+s-k)=i+s by omega,iter_add,ret]
        exact min0 _ (by omega)
    omega
  obtain ⟨p,pk,_,hcut,_⟩:=anchor_crossing_obstruction hn hk ret ns oa he
  have mcut: m≤anchorCut A := (min0 p pk).trans hcut
  have m32:=minimum_of_verified_basin hn hk ret ns basin32 i ik
  change 32≤m at m32
  have cp : k≤strongPeriodCap A := Nat.le_min.mpr ⟨(row_period_bound hn hk ret ns first oa he).2,(linear_row_period hn hk ret first oa he).2⟩
  have ⟨rotO,rotH⟩:=rotated_counts_at ret i
  have fr : countDen (0+oddSteps (trace k m)) (0+halves (trace k m))=A := by
    dsimp only [m,countDen];rw [zero_add,zero_add,rotO,rotH];exact reduced
  have yes:=scan_hit hk cp cyc low fr
  unfold fastRow;rw [List.any_eq_true]
  exact ⟨m,List.mem_range.mpr (by omega),Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),yes⟩⟩

/-- Each remaining row is an exact finite check using gap-adaptive cutoffs
and early descent from a prospective minimum. No bound on A follows. -/
theorem noOtherCycle_iff_fastRows : NoOtherCycle ↔ ∀A,94≤A → fastRow A=false := by
  constructor
  · intro h A _
    by_contra! nfalse
    have yes : fastRow A=true := Bool.eq_true_of_not_eq_false nfalse
    unfold fastRow at yes
    obtain ⟨n,_,both⟩:=List.any_eq_true.mp yes
    obtain ⟨large,scan⟩:=Bool.and_eq_true_iff.mp both
    have nl : 4<n:=of_decide_eq_true large
    obtain ⟨k,kp,_,ret,_⟩:=scan_sound scan
    rcases h n k (by omega) kp ret with h|h|h <;> omega
  · intro rows n per pn pp pc
    change Standard n
    by_contra ns
    obtain ⟨k,kp,ret,first⟩:=exists_first_return pp pc
    let a:=oddSteps (trace k n)
    let b:=halves (trace k n)
    let g:=a.gcd b
    let A:=a/g
    let B:=b/g
    have oa : oddSteps (trace k n)=A*g := (Nat.div_mul_cancel (Nat.gcd_dvd_left a b)).symm
    have he : halves (trace k n)=B*g := (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm
    have yes:=row_of_first_return pn kp ret ns first oa he (by rfl)
    have no:=rows A (reduced_odd_at_least_94 pn kp ret ns oa he)
    rw [no] at yes;contradiction
end CollatzLib.CycleShape
