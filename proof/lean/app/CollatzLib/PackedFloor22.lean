import CollatzLib.PackedBasin
import CollatzLib.PackedFloor21
import CollatzLib.PackedPage21_0
import CollatzLib.PackedPage21_1
import CollatzLib.PackedPage21_2
import CollatzLib.PackedPage21_3
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private theorem ab21_0:Dense 16 21 32 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨148,recov21_0b32⟩
  by_cases e:k=1
  · subst k;exact ⟨143,recov21_0b33⟩
  by_cases e:k=2
  · subst k;exact ⟨224,recov21_0b34⟩
  by_cases e:k=3
  · subst k;exact ⟨167,recov21_0b35⟩
  by_cases e:k=4
  · subst k;exact ⟨142,recov21_0b36⟩
  by_cases e:k=5
  · subst k;exact ⟨154,recov21_0b37⟩
  by_cases e:k=6
  · subst k;exact ⟨221,recov21_0b38⟩
  have e:k=7:=by omega
  subst k;exact ⟨177,recov21_0b39⟩
private theorem ab21_1:Dense 16 21 40 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨188,recov21_1b40⟩
  by_cases e:k=1
  · subst k;exact ⟨175,recov21_1b41⟩
  by_cases e:k=2
  · subst k;exact ⟨215,recov21_1b42⟩
  by_cases e:k=3
  · subst k;exact ⟨150,recov21_1b43⟩
  by_cases e:k=4
  · subst k;exact ⟨153,recov21_1b44⟩
  by_cases e:k=5
  · subst k;exact ⟨185,recov21_1b45⟩
  by_cases e:k=6
  · subst k;exact ⟨172,recov21_1b46⟩
  have e:k=7:=by omega
  subst k;exact ⟨212,recov21_1b47⟩
private theorem ab21_2:Dense 16 21 48 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨193,recov21_2b48⟩
  by_cases e:k=1
  · subst k;exact ⟨158,recov21_2b49⟩
  by_cases e:k=2
  · subst k;exact ⟨185,recov21_2b50⟩
  by_cases e:k=3
  · subst k;exact ⟨223,recov21_2b51⟩
  by_cases e:k=4
  · subst k;exact ⟨188,recov21_2b52⟩
  by_cases e:k=5
  · subst k;exact ⟨166,recov21_2b53⟩
  by_cases e:k=6
  · subst k;exact ⟨190,recov21_2b54⟩
  have e:k=7:=by omega
  subst k;exact ⟨158,recov21_2b55⟩
private theorem ab21_3:Dense 16 21 56 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨188,recov21_3b56⟩
  by_cases e:k=1
  · subst k;exact ⟨220,recov21_3b57⟩
  by_cases e:k=2
  · subst k;exact ⟨179,recov21_3b58⟩
  by_cases e:k=3
  · subst k;exact ⟨176,recov21_3b59⟩
  by_cases e:k=4
  · subst k;exact ⟨187,recov21_3b60⟩
  by_cases e:k=5
  · subst k;exact ⟨214,recov21_3b61⟩
  by_cases e:k=6
  · subst k;exact ⟨193,recov21_3b62⟩
  have e:k=7:=by omega
  subst k;exact ⟨214,recov21_3b63⟩
theorem reaches22:ReachesBase (2^22):=
  dense_floor (d:=16) (h:=21) (f:=32) (by decide) (Dense.join (Dense.join ab21_0 ab21_1) (Dense.join ab21_2 ab21_3)) reaches21
end CollatzLib.CycleShape.Packed
