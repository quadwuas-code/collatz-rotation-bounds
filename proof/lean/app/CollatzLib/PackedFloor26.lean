import CollatzLib.PackedCover
import CollatzLib.PackedFloor25
import CollatzLib.PackedStripePage25_0
import CollatzLib.PackedStripePage25_1
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private theorem ab25_0:Sparse 16 25 2 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨254,recov25_0r27⟩
  · exact ⟨259,recov25_0r31⟩
  · exact ⟨246,recov25_0r47⟩
  · exact ⟨223,recov25_0r63⟩
  · exact ⟨218,recov25_0r71⟩
  · exact ⟨220,recov25_0r91⟩
  · exact ⟨268,recov25_0r103⟩
  · exact ⟨232,recov25_0r111⟩
  · exact ⟨221,recov25_0r127⟩
  · exact ⟨249,recov25_0r155⟩
  · exact ⟨229,recov25_0r159⟩
  · exact ⟨229,recov25_0r167⟩
  · exact ⟨286,recov25_0r191⟩
  · exact ⟨199,recov25_0r207⟩
  · exact ⟨270,recov25_0r223⟩
  · exact ⟨218,recov25_0r231⟩
  · exact ⟨243,recov25_0r239⟩
  · exact ⟨223,recov25_0r251⟩
  · exact ⟨273,recov25_0r255⟩
private theorem ab25_1:Sparse 16 25 3 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨315,recov25_1r27⟩
  · exact ⟨264,recov25_1r31⟩
  · exact ⟨250,recov25_1r47⟩
  · exact ⟨201,recov25_1r63⟩
  · exact ⟨253,recov25_1r71⟩
  · exact ⟨238,recov25_1r91⟩
  · exact ⟨242,recov25_1r103⟩
  · exact ⟨225,recov25_1r111⟩
  · exact ⟨312,recov25_1r127⟩
  · exact ⟨228,recov25_1r155⟩
  · exact ⟨242,recov25_1r159⟩
  · exact ⟨252,recov25_1r167⟩
  · exact ⟨204,recov25_1r191⟩
  · exact ⟨256,recov25_1r207⟩
  · exact ⟨222,recov25_1r223⟩
  · exact ⟨207,recov25_1r231⟩
  · exact ⟨236,recov25_1r239⟩
  · exact ⟨228,recov25_1r251⟩
  · exact ⟨380,recov25_1r255⟩
theorem reaches26:ReachesBase (2^26):=
  sparse_floor (d:=16) (h:=25) (f:=2) (by decide) (by decide) (Sparse.join ab25_0 ab25_1) reaches25
end CollatzLib.CycleShape.Packed
