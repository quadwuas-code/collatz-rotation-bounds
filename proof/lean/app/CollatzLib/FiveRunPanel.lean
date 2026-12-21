import CollatzLib.FiveRunHeight
namespace CollatzLib.CycleShape.FiveRuns
open Collatz TurnSpread ValuationDistance
/-- Exactly a maximal common run ending in a differing true valuation.
The initial odd states need not themselves be near one another. -/
structure Panel where
  x:Nat
  y:Nat
  pre:Nat
  ox:x%2=1
  oy:y%2=1
  same:oddWord pre x=oddWord pre y
  last:hopExp (hopIter pre x)≠hopExp (hopIter pre y)
namespace Panel
def len (p:Panel):Nat:=p.pre+1
noncomputable def X (p:Panel):Nat:=hopIter p.len p.x
noncomputable def Y (p:Panel):Nat:=hopIter p.len p.y
noncomputable def ex (p:Panel):Nat:=hopExp (hopIter p.pre p.x)
noncomputable def ey (p:Panel):Nat:=hopExp (hopIter p.pre p.y)
noncomputable def base (p:Panel):Nat:=min p.ex p.ey
noncomputable def dx (p:Panel):Nat:=p.ex-p.base
noncomputable def dy (p:Panel):Nat:=p.ey-p.base
noncomputable def fee (p:Panel):Nat:=hopTime p.pre p.x+p.base
noncomputable def excess (p:Panel):Nat:=p.fee-p.len

theorem shared_clock (p:Panel):hopTime p.pre p.x=hopTime p.pre p.y:=by
  have q:=congrArg clock p.same
  rw [oddWord_clock _ _ p.ox,oddWord_clock _ _ p.oy] at q;exact q
theorem base_pos (p:Panel):0<p.base:=by
  exact lt_min (hopExp_pos (hop_bridge p.pre p.x p.ox).2.2.1) (hopExp_pos (hop_bridge p.pre p.y p.oy).2.2.1)
theorem len_fee (p:Panel):p.len+p.excess=p.fee:=by
  have h:=clock_length (oddWord p.pre p.x)
  rw [oddWord_length,oddWord_clock _ _ p.ox] at h
  have bp:=p.base_pos
  dsimp only [len,fee,excess];omega
theorem extras (p:Panel):p.dx=0 ∧ 0<p.dy ∨ 0<p.dx ∧ p.dy=0:=by
  have h:p.ex≠p.ey:=p.last;dsimp only [dx,dy,base];omega
theorem clocks (p:Panel):
    hopTime p.len p.x=p.fee+p.dx ∧ hopTime p.len p.y=p.fee+p.dy:=by
  have c:=p.shared_clock
  have e:= (hop_chain p.pre 1 p.x).2;have f:= (hop_chain p.pre 1 p.y).2
  change hopTime p.len p.x=hopTime p.pre p.x+(p.ex+0) at e
  change hopTime p.len p.y=hopTime p.pre p.y+(p.ey+0) at f
  dsimp only [fee,dx,dy,base];omega

theorem signed (p:Panel):∃g:ℤ,(p.y:ℤ)-p.x=2^p.fee*g ∧
    3^p.len*g=2^p.dy*(p.Y:ℤ)-2^p.dx*(p.X:ℤ):=by
  have w:=oddWord_follows p.pre p.y p.oy;rw [←p.same] at w
  have ex:p.base+p.dx=p.ex:=by dsimp only [base,dx];omega
  have ey:p.base+p.dy=p.ey:=by dsimp only [base,dy];omega
  have lx:2^(p.base+p.dx)*p.X=3*hopIter p.pre p.x+1:=by
    rw [ex];dsimp only [X,len];rw [(hop_chain p.pre 1 p.x).1]
    exact (hop_factor (hopIter p.pre p.x)).1.symm
  have ly:2^(p.base+p.dy)*p.Y=3*hopIter p.pre p.y+1:=by
    rw [ey];dsimp only [Y,len];rw [(hop_chain p.pre 1 p.y).1]
    exact (hop_factor (hopIter p.pre p.y)).1.symm
  obtain ⟨g,c,d⟩:=ThreeLap.mismatch_quotient (oddWord_follows p.pre p.x p.ox) w lx ly
  rw [oddWord_clock _ _ p.ox] at c;rw [oddWord_length] at d
  exact ⟨g,c,d⟩
theorem min_toll (p:Panel){m t:Nat}(tl:t<p.len):
    (hopIter t p.x=m→p.x≤2^p.excess*m) ∧ (hopIter t p.y=m→p.y≤2^p.excess*m):=by
  have pre:t≤p.pre:=by change t<p.pre+1 at tl;omega
  constructor
  · exact minimum_inside p.ox pre p.base_pos
  · intro hit;have z:=minimum_inside p.oy pre p.base_pos hit;rw [←p.shared_clock] at z;exact z
end Panel

theorem first_diff {n x y:Nat}(hlt:leadOdd n x y<n):
    hopExp (hopIter (leadOdd n x y) x)≠hopExp (hopIter (leadOdd n x y) y):=by
  induction n generalizing x y with
  | zero=>omega
  | succ n ih=>
    by_cases eq:hopExp x=hopExp y
    · simp only [leadOdd,if_pos eq] at hlt ⊢
      exact ih (by omega)
    · simp only [leadOdd,if_neg eq,hopIter];exact eq

end CollatzLib.CycleShape.FiveRuns
