import CollatzLib.PackedBasin
import CollatzLib.PackedFloor20
import CollatzLib.PackedPage20_0
import CollatzLib.PackedPage20_1
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private theorem ab20_0:Dense 16 20 16 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨162,recov20_0b16⟩
  by_cases e:k=1
  · subst k;exact ⟨224,recov20_0b17⟩
  by_cases e:k=2
  · subst k;exact ⟨145,recov20_0b18⟩
  by_cases e:k=3
  · subst k;exact ⟨167,recov20_0b19⟩
  by_cases e:k=4
  · subst k;exact ⟨188,recov20_0b20⟩
  by_cases e:k=5
  · subst k;exact ⟨224,recov20_0b21⟩
  by_cases e:k=6
  · subst k;exact ⟨226,recov20_0b22⟩
  have e:k=7:=by omega
  subst k;exact ⟨188,recov20_0b23⟩
private theorem ab20_1:Dense 16 20 24 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨161,recov20_1b24⟩
  by_cases e:k=1
  · subst k;exact ⟨223,recov20_1b25⟩
  by_cases e:k=2
  · subst k;exact ⟨185,recov20_1b26⟩
  by_cases e:k=3
  · subst k;exact ⟨172,recov20_1b27⟩
  by_cases e:k=4
  · subst k;exact ⟨226,recov20_1b28⟩
  by_cases e:k=5
  · subst k;exact ⟨161,recov20_1b29⟩
  by_cases e:k=6
  · subst k;exact ⟨187,recov20_1b30⟩
  have e:k=7:=by omega
  subst k;exact ⟨223,recov20_1b31⟩
theorem reaches21:ReachesBase (2^21):=
  dense_floor (d:=16) (h:=20) (f:=16) (by decide) (Dense.join ab20_0 ab20_1) reaches20
end CollatzLib.CycleShape.Packed
