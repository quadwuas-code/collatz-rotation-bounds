import CollatzLib.PackedBasin
import CollatzLib.PackedFloor18
import CollatzLib.PackedPage18_0
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private theorem ab18_0:Dense 16 18 4 4:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨164,recov18_0b4⟩
  by_cases e:k=1
  · subst k;exact ⟨174,recov18_0b5⟩
  by_cases e:k=2
  · subst k;exact ⟨168,recov18_0b6⟩
  have e:k=3:=by omega
  subst k;exact ⟨176,recov18_0b7⟩
theorem reaches19:ReachesBase (2^19):=
  dense_floor (d:=16) (h:=18) (f:=4) (by decide) ab18_0 reaches18
end CollatzLib.CycleShape.Packed
