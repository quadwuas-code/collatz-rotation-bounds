import CollatzLib.PackedCover
import CollatzLib.PackedFloor23
import CollatzLib.PackedStripePage23_0
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private theorem ab23_0:Sparse 15 23 1 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨250,recov23_0r27⟩
  · exact ⟨219,recov23_0r31⟩
  · exact ⟨204,recov23_0r47⟩
  · exact ⟨199,recov23_0r63⟩
  · exact ⟨203,recov23_0r71⟩
  · exact ⟨211,recov23_0r91⟩
  · exact ⟨302,recov23_0r103⟩
  · exact ⟨182,recov23_0r111⟩
  · exact ⟨230,recov23_0r127⟩
  · exact ⟨196,recov23_0r155⟩
  · exact ⟨198,recov23_0r159⟩
  · exact ⟨210,recov23_0r167⟩
  · exact ⟨229,recov23_0r191⟩
  · exact ⟨172,recov23_0r207⟩
  · exact ⟨181,recov23_0r223⟩
  · exact ⟨202,recov23_0r231⟩
  · exact ⟨197,recov23_0r239⟩
  · exact ⟨193,recov23_0r251⟩
  · exact ⟨247,recov23_0r255⟩
theorem reaches24:ReachesBase (2^24):=
  sparse_floor (d:=15) (h:=23) (f:=1) (by decide) (by decide) ab23_0 reaches23
end CollatzLib.CycleShape.Packed
