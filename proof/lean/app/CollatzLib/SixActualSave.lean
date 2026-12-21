import CollatzLib.SixActualCore
namespace CollatzLib.CycleShape.FiveRuns.SixPrice
open Collatz RankRate Circuit
/-- Fin-index versions used at the computation-to-arithmetic boundary. -/
def Saved (d:Data)(s:List Nat):Prop:=
  (∃(i:Fin 6)(v z:Fin 2)(h:Fin (2+z.val)),
    1000*(d.firstCost s i v z-d.firstMag s i v h)+d.period < 0) ∨
  (∃(i:Fin 6)(v w u z:Fin 2)(h:Fin 4),
    d.eta ≤ d.L ((i.val+1)%6) ∧ 1000*(d.secondCost s i v w u z-d.secondMag s i v w u z h)+d.period < 0)
theorem saved_of_no_escape {d:Data}{s:List Nat}(fail:¬d.NoSave s):Saved d s:=by
  by_contra no;apply fail;constructor
  · intro i il v vl z zl h hl
    apply le_of_not_gt;intro xx;exact no (Or.inl ⟨⟨i,il⟩,⟨v,by omega⟩,⟨z,by omega⟩,⟨h,hl⟩,xx⟩)
  · intro i il guard v vl w wl u ul z zl h hl
    apply le_of_not_gt;intro xx;exact no (Or.inr ⟨⟨i,il⟩,⟨v,by omega⟩,⟨w,by omega⟩,⟨u,by omega⟩,⟨z,by omega⟩,⟨h,hl⟩,guard,xx⟩)
namespace Actual
theorem bits_length {a b m:Nat}(c:Necklace 6 a b m):(bits c).length=6:=by simp [bits]
theorem bits_le {a b m:Nat}(c:Necklace 6 a b m){i:Nat}(mem:i∈bits c):i≤1:=by
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp mem;dsimp only [bit];split <;> decide
end Actual
end CollatzLib.CycleShape.FiveRuns.SixPrice
