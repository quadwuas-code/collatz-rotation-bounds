import CollatzLib.PackedBasin
import CollatzLib.PackedPage17_0
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private theorem ab17_0:Dense 16 17 2 2:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨122,recov17_0b2⟩
  have e:k=1:=by omega
  subst k;exact ⟨127,recov17_0b3⟩
theorem reaches18:ReachesBase (2^18):=
  dense_floor (d:=16) (h:=17) (f:=2) (by decide) ab17_0 base
end CollatzLib.CycleShape.Packed
