import CollatzLib.FastRows
import CollatzLib.CycleLogGap
namespace CollatzLib.CycleShape
open Collatz

theorem periodic_trace_counts {k n : ℕ} (ret : iterate k n=n) (j : ℕ) :
    oddSteps (trace (j*k) n)=j*oddSteps (trace k n) ∧
    halves (trace (j*k) n)=j*halves (trace k n) := by
  induction j with
  | zero => simp [trace,oddSteps,halves]
  | succ j ih => rw [Nat.succ_mul,trace_add,iterate_mul_period ret,odd_append,halves_append,ih.1,ih.2,Nat.succ_mul,Nat.succ_mul];exact ⟨rfl,rfl⟩

theorem reduced_period_invariant {n k p : ℕ} (kp : 0<k) (pp : 0<p)
    (kr : iterate k n=n) (pr : iterate p n=n) : reducedOdd (trace k n)=reducedOdd (trace p n) := by
  have scale {t m : ℕ} (mp : 0<m) (ret : iterate t n=n) :
      reducedOdd (trace (m*t) n)=reducedOdd (trace t n) := by
    obtain ⟨odd,half⟩:=periodic_trace_counts ret m
    unfold reducedOdd;rw [odd,half,Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ mp]
  rw [←scale pp kr,Nat.mul_comm,scale kp pr]

theorem reduced_at_odd_member {n k z : ℕ} (ret : iterate k n=n) (mem : z∈oddValues k n) :
    iterate k z=z ∧ reducedOdd (trace k z)=reducedOdd (trace k n) := by
  obtain ⟨j,_,e,_⟩:=oddValues_mem mem;subst z
  obtain ⟨o,h⟩:=rotated_counts_at ret j
  constructor
  · rw [←iter_add,Nat.add_comm,iter_add,ret]
  · simp only [reducedOdd,o,h]

structure RowReturn (A : ℕ) where
  n : ℕ
  k : ℕ
  B : ℕ
  g : ℕ
  hn : 0<n
  hk : 0<k
  hg : 0<g
  ns : ¬Standard n
  ret : iterate k n=n
  first : ∀j,0<j → j<k → iterate j n≠n
  odd : oddSteps (trace k n)=A*g
  half : halves (trace k n)=B*g
  reduced : reducedOdd (trace k n)=A

theorem rowReturn_nonempty {A : ℕ} (hit : fastRow A=true) : Nonempty (RowReturn A) := by
  unfold fastRow at hit
  obtain ⟨n,_,ok⟩:=List.any_eq_true.mp hit
  obtain ⟨big,sc⟩:=Bool.and_eq_true_iff.mp ok
  have nb : 4<n:=of_decide_eq_true big
  obtain ⟨t,tp,_,rt,red⟩:=scan_sound sc
  change (0+oddSteps (trace t n))/(0+oddSteps (trace t n)).gcd (0+halves (trace t n))=A at red
  simp only [zero_add] at red
  obtain ⟨k,kp,rk,first⟩:=exists_first_return tp rt
  let a:=oddSteps (trace k n)
  let b:=halves (trace k n)
  let g:=a.gcd b
  have eq : reducedOdd (trace k n)=A := (reduced_period_invariant kp tp rk rt).trans red
  have oz:=cycle_has_odd (by omega : 0<n) kp rk
  have gp : 0<g:=Nat.gcd_pos_of_pos_left _ oz
  refine ⟨⟨n,k,b/g,g,by omega,kp,gp,by unfold Standard;omega,rk,first,?_,?_,eq⟩⟩
  · change a=A*g
    have e:a/g=A:=eq
    rw [←e,Nat.div_mul_cancel (Nat.gcd_dvd_left a b)]
  · exact (Nat.div_mul_cancel (Nat.gcd_dvd_right a b)).symm

def RowReturn.odds {A : ℕ} (w : RowReturn A) := (oddValues w.k w.n).toFinset

theorem RowReturn.disjoint {A C : ℕ} (w : RowReturn A) (v : RowReturn C) (ne : A≠C) :
    Disjoint w.odds v.odds := by
  apply Finset.disjoint_left.mpr
  intro z hz hv
  obtain ⟨a,ar⟩:=reduced_at_odd_member w.ret (List.mem_toFinset.mp hz)
  obtain ⟨b,br⟩:=reduced_at_odd_member v.ret (List.mem_toFinset.mp hv)
  exact ne <| (ar.trans w.reduced).symm.trans ((reduced_period_invariant w.hk v.hk a b).trans (br.trans v.reduced))

end CollatzLib.CycleShape
