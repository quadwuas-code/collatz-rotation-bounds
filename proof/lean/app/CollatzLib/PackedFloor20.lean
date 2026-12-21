import CollatzLib.PackedBasin
import CollatzLib.PackedFloor19
import CollatzLib.PackedPage19_0
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private theorem ab19_0:Dense 16 19 8 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨170,recov19_0b8⟩
  by_cases e:k=1
  · subst k;exact ⟨178,recov19_0b9⟩
  by_cases e:k=2
  · subst k;exact ⟨175,recov19_0b10⟩
  by_cases e:k=3
  · subst k;exact ⟨172,recov19_0b11⟩
  by_cases e:k=4
  · subst k;exact ⟨199,recov19_0b12⟩
  by_cases e:k=5
  · subst k;exact ⟨177,recov19_0b13⟩
  by_cases e:k=6
  · subst k;exact ⟨185,recov19_0b14⟩
  have e:k=7:=by omega
  subst k;exact ⟨193,recov19_0b15⟩
theorem reaches20:ReachesBase (2^20):=
  dense_floor (d:=16) (h:=19) (f:=8) (by decide) ab19_0 reaches19
end CollatzLib.CycleShape.Packed
