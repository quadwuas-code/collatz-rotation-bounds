import Collatz.Statement
import CollatzLib.PackedCover
namespace CollatzLib.CycleShape.Packed

private theorem raw_add (s t n:Nat):
    Collatz.iterate (s+t) n=Collatz.iterate t (Collatz.iterate s n):=by
  induction s generalizing n with
  | zero => simp [Collatz.iterate]
  | succ s ih=>rw [Nat.succ_add];exact ih (Collatz.step n)

private theorem raw_one (n:Nat):
    Collatz.iterate (1+pOdd n) n=scalarStep n:=by
  by_cases even:n%2=0
  · simp [pOdd,scalarStep,Collatz.iterate,Collatz.step,even]
  · have next:(3*n+1)%2=0:=by omega
    simp [pOdd,scalarStep,Collatz.iterate,Collatz.step,even,next]

/-- Exact transfer to the unchanged frozen ordinary map, with no
Mathlib dependency and no claim about an unverified finite range. -/
theorem raw_clock (t n:Nat):
    Collatz.iterate (t+pCount t n) n=scalarIter t n:=by
  induction t generalizing n with
  | zero=>rfl
  | succ t ih=>
    have eq:(t+1)+pCount (t+1) n=(1+pOdd n)+(t+pCount t (scalarStep n)):=by
      exact (by simp only [pCount];omega)
    rw [eq,raw_add,raw_one,ih]
    rfl

def PureRawBasin (X:Nat):Prop:=∀x,0<x → x<X → ∃j,Collatz.iterate j x=1

theorem raw_compose {X:Nat}(first:ReachesBase X)(small:PureRawBasin 131072):PureRawBasin X:=by
  intro x xp bound
  obtain ⟨t,p,lo⟩:=first x xp bound
  obtain ⟨s,one⟩:=small _ p lo
  exact ⟨t+pCount t x+s,by rw [raw_add,raw_clock,one]⟩
end CollatzLib.CycleShape.Packed
