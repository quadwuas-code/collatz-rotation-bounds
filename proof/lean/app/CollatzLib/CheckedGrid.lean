import CollatzLib.HarmonicGrid
import CollatzLib.TailArithmetic
namespace CollatzLib.CycleShape

def gateCheck (P Y U X m d Q c depth oldCap oldScore newCap newScore : ℕ) : Bool :=
  decide (0<P ∧ 0<U ∧ U≤X ∧ d≤m ∧ c*d.factorial*(m-d).factorial=m.factorial ∧
    X≤2^(m+1)*Q ∧
    2^d*3^d*X+3^d*2^(m+1)≤2^d*2^(m+1)*Y ∧
    oldCap+(Q-Q/3)*tailEstimate m depth d c≤newCap ∧
    oldScore≤newScore ∧ P*newCap*(X-U)≤(newScore-oldScore)*U*X)

/-- A single independent kernel arithmetic check transfers a smaller
height census and the previous consecutive harmonic interval. A supplied
binomial is checked by multiplying factorials, not by an opaque oracle. -/
theorem check_grid_node {P Y U X m d Q c depth oldCap oldScore newCap newScore : ℕ}
    (priorC : OddCensus Y oldCap) (priorS : GridScore P U oldScore)
    (ck : gateCheck P Y U X m d Q c depth oldCap oldScore newCap newScore=true) :
    OddCensus X newCap ∧ GridScore P X newScore := by
  unfold gateCheck at ck
  obtain ⟨pp,up,ux,dm,bin,cover,height,cap,score,money⟩:=of_decide_eq_true ck
  have eq:=Nat.choose_mul_factorial_mul_factorial dm
  have same:m.choose d=c := by
    have a : m.choose d*d.factorial*(m-d).factorial=c*d.factorial*(m-d).factorial := eq.trans bin.symm
    exact (Nat.mul_right_cancel (Nat.factorial_pos _) (Nat.mul_right_cancel (Nat.factorial_pos _) a))
  have help:=tailEstimate_upper m depth d
  rw [same] at help
  have cert:OddCensus X newCap:=(priorC.gate cover height).weaken
    ((Nat.add_le_add_left (Nat.mul_le_mul_left (Q-Q/3) help) _).trans cap)
  refine ⟨cert,?_⟩
  have s:=GridScore.advance pp up ux priorS cert money
  rwa [Nat.add_sub_of_le score] at s
end CollatzLib.CycleShape
