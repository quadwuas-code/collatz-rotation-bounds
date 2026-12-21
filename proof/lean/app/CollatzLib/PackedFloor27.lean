import CollatzLib.PackedCover
import CollatzLib.PackedFloor26
import CollatzLib.PackedStripePage26_0
import CollatzLib.PackedStripePage26_1
import CollatzLib.PackedStripePage26_2
import CollatzLib.PackedStripePage26_3
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private theorem ab26_0:Sparse 16 26 4 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨218,recov26_0r27⟩
  · exact ⟨207,recov26_0r31⟩
  · exact ⟨232,recov26_0r47⟩
  · exact ⟨251,recov26_0r63⟩
  · exact ⟨181,recov26_0r71⟩
  · exact ⟨219,recov26_0r91⟩
  · exact ⟨237,recov26_0r103⟩
  · exact ⟨264,recov26_0r111⟩
  · exact ⟨216,recov26_0r127⟩
  · exact ⟨267,recov26_0r155⟩
  · exact ⟨284,recov26_0r159⟩
  · exact ⟨245,recov26_0r167⟩
  · exact ⟨240,recov26_0r191⟩
  · exact ⟨240,recov26_0r207⟩
  · exact ⟨200,recov26_0r223⟩
  · exact ⟨243,recov26_0r231⟩
  · exact ⟨243,recov26_0r239⟩
  · exact ⟨222,recov26_0r251⟩
  · exact ⟨283,recov26_0r255⟩
private theorem ab26_1:Sparse 16 26 5 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨254,recov26_1r27⟩
  · exact ⟨259,recov26_1r31⟩
  · exact ⟨207,recov26_1r47⟩
  · exact ⟨234,recov26_1r63⟩
  · exact ⟨202,recov26_1r71⟩
  · exact ⟨224,recov26_1r91⟩
  · exact ⟨216,recov26_1r103⟩
  · exact ⟨232,recov26_1r111⟩
  · exact ⟨286,recov26_1r127⟩
  · exact ⟨240,recov26_1r155⟩
  · exact ⟨224,recov26_1r159⟩
  · exact ⟨221,recov26_1r167⟩
  · exact ⟨304,recov26_1r191⟩
  · exact ⟨220,recov26_1r207⟩
  · exact ⟨243,recov26_1r223⟩
  · exact ⟨267,recov26_1r231⟩
  · exact ⟨350,recov26_1r239⟩
  · exact ⟨261,recov26_1r251⟩
  · exact ⟨375,recov26_1r255⟩
private theorem ab26_2:Sparse 16 26 6 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨250,recov26_2r27⟩
  · exact ⟨210,recov26_2r31⟩
  · exact ⟨220,recov26_2r47⟩
  · exact ⟨236,recov26_2r63⟩
  · exact ⟨231,recov26_2r71⟩
  · exact ⟨328,recov26_2r91⟩
  · exact ⟨242,recov26_2r103⟩
  · exact ⟨258,recov26_2r111⟩
  · exact ⟨237,recov26_2r127⟩
  · exact ⟨255,recov26_2r155⟩
  · exact ⟨275,recov26_2r159⟩
  · exact ⟨212,recov26_2r167⟩
  · exact ⟨255,recov26_2r191⟩
  · exact ⟨207,recov26_2r207⟩
  · exact ⟨214,recov26_2r223⟩
  · exact ⟨225,recov26_2r231⟩
  · exact ⟨283,recov26_2r239⟩
  · exact ⟨258,recov26_2r251⟩
  · exact ⟨266,recov26_2r255⟩
private theorem ab26_3:Sparse 16 26 7 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨241,recov26_3r27⟩
  · exact ⟨239,recov26_3r31⟩
  · exact ⟨258,recov26_3r47⟩
  · exact ⟨215,recov26_3r63⟩
  · exact ⟨215,recov26_3r71⟩
  · exact ⟨242,recov26_3r91⟩
  · exact ⟨266,recov26_3r103⟩
  · exact ⟨223,recov26_3r111⟩
  · exact ⟨241,recov26_3r127⟩
  · exact ⟨211,recov26_3r155⟩
  · exact ⟨250,recov26_3r159⟩
  · exact ⟨283,recov26_3r167⟩
  · exact ⟨261,recov26_3r191⟩
  · exact ⟨242,recov26_3r207⟩
  · exact ⟨223,recov26_3r223⟩
  · exact ⟨325,recov26_3r231⟩
  · exact ⟨261,recov26_3r239⟩
  · exact ⟨244,recov26_3r251⟩
  · exact ⟨377,recov26_3r255⟩
theorem reaches27:ReachesBase (2^27):=
  sparse_floor (d:=16) (h:=26) (f:=4) (by decide) (by decide) (Sparse.join (Sparse.join ab26_0 ab26_1) (Sparse.join ab26_2 ab26_3)) reaches26
end CollatzLib.CycleShape.Packed
