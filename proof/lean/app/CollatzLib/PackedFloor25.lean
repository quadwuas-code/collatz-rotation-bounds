import CollatzLib.PackedCover
import CollatzLib.PackedFloor24
import CollatzLib.PackedStripePage24_0
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private theorem ab24_0:Sparse 16 24 1 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨232,recov24_0r27⟩
  · exact ⟨199,recov24_0r31⟩
  · exact ⟨229,recov24_0r47⟩
  · exact ⟨198,recov24_0r63⟩
  · exact ⟨205,recov24_0r71⟩
  · exact ⟨193,recov24_0r91⟩
  · exact ⟨269,recov24_0r103⟩
  · exact ⟨232,recov24_0r111⟩
  · exact ⟨292,recov24_0r127⟩
  · exact ⟨286,recov24_0r155⟩
  · exact ⟨231,recov24_0r159⟩
  · exact ⟨225,recov24_0r167⟩
  · exact ⟨291,recov24_0r191⟩
  · exact ⟨288,recov24_0r207⟩
  · exact ⟨188,recov24_0r223⟩
  · exact ⟨218,recov24_0r231⟩
  · exact ⟨283,recov24_0r239⟩
  · exact ⟨232,recov24_0r251⟩
  · exact ⟨299,recov24_0r255⟩
theorem reaches25:ReachesBase (2^25):=
  sparse_floor (d:=16) (h:=24) (f:=1) (by decide) (by decide) ab24_0 reaches24
end CollatzLib.CycleShape.Packed
