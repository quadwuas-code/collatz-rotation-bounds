import CollatzLib.PackedCover
import CollatzLib.PackedFloor27
import CollatzLib.PackedStripePage27_0
import CollatzLib.PackedStripePage27_1
import CollatzLib.PackedStripePage27_2
import CollatzLib.PackedStripePage27_3
import CollatzLib.PackedStripePage27_4
import CollatzLib.PackedStripePage27_5
import CollatzLib.PackedStripePage27_6
import CollatzLib.PackedStripePage27_7
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private theorem ab27_0:Sparse 16 27 8 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨238,recov27_0r27⟩
  · exact ⟨272,recov27_0r31⟩
  · exact ⟨196,recov27_0r47⟩
  · exact ⟨276,recov27_0r63⟩
  · exact ⟨265,recov27_0r71⟩
  · exact ⟨265,recov27_0r91⟩
  · exact ⟨235,recov27_0r103⟩
  · exact ⟨229,recov27_0r111⟩
  · exact ⟨287,recov27_0r127⟩
  · exact ⟨204,recov27_0r155⟩
  · exact ⟨300,recov27_0r159⟩
  · exact ⟨196,recov27_0r167⟩
  · exact ⟨221,recov27_0r191⟩
  · exact ⟨224,recov27_0r207⟩
  · exact ⟨230,recov27_0r223⟩
  · exact ⟨343,recov27_0r231⟩
  · exact ⟨219,recov27_0r239⟩
  · exact ⟨219,recov27_0r251⟩
  · exact ⟨268,recov27_0r255⟩
private theorem ab27_1:Sparse 16 27 9 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨231,recov27_1r27⟩
  · exact ⟨229,recov27_1r31⟩
  · exact ⟨284,recov27_1r47⟩
  · exact ⟨207,recov27_1r63⟩
  · exact ⟨246,recov27_1r71⟩
  · exact ⟨223,recov27_1r91⟩
  · exact ⟨273,recov27_1r103⟩
  · exact ⟨186,recov27_1r111⟩
  · exact ⟨216,recov27_1r127⟩
  · exact ⟨297,recov27_1r155⟩
  · exact ⟨232,recov27_1r159⟩
  · exact ⟨181,recov27_1r167⟩
  · exact ⟨227,recov27_1r191⟩
  · exact ⟨212,recov27_1r207⟩
  · exact ⟨243,recov27_1r223⟩
  · exact ⟨266,recov27_1r231⟩
  · exact ⟨221,recov27_1r239⟩
  · exact ⟨224,recov27_1r251⟩
  · exact ⟨321,recov27_1r255⟩
private theorem ab27_2:Sparse 16 27 10 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨240,recov27_2r27⟩
  · exact ⟨212,recov27_2r31⟩
  · exact ⟨213,recov27_2r47⟩
  · exact ⟨259,recov27_2r63⟩
  · exact ⟨220,recov27_2r71⟩
  · exact ⟨232,recov27_2r91⟩
  · exact ⟨254,recov27_2r103⟩
  · exact ⟨248,recov27_2r111⟩
  · exact ⟨286,recov27_2r127⟩
  · exact ⟨229,recov27_2r155⟩
  · exact ⟨264,recov27_2r159⟩
  · exact ⟨205,recov27_2r167⟩
  · exact ⟨367,recov27_2r191⟩
  · exact ⟨213,recov27_2r207⟩
  · exact ⟨205,recov27_2r223⟩
  · exact ⟨204,recov27_2r231⟩
  · exact ⟨294,recov27_2r239⟩
  · exact ⟨281,recov27_2r251⟩
  · exact ⟨251,recov27_2r255⟩
private theorem ab27_3:Sparse 16 27 11 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨258,recov27_3r27⟩
  · exact ⟨210,recov27_3r31⟩
  · exact ⟨209,recov27_3r47⟩
  · exact ⟨224,recov27_3r63⟩
  · exact ⟨308,recov27_3r71⟩
  · exact ⟨299,recov27_3r91⟩
  · exact ⟨326,recov27_3r103⟩
  · exact ⟨213,recov27_3r111⟩
  · exact ⟨302,recov27_3r127⟩
  · exact ⟨215,recov27_3r155⟩
  · exact ⟨259,recov27_3r159⟩
  · exact ⟨210,recov27_3r167⟩
  · exact ⟨224,recov27_3r191⟩
  · exact ⟨267,recov27_3r207⟩
  · exact ⟨345,recov27_3r223⟩
  · exact ⟨302,recov27_3r231⟩
  · exact ⟨236,recov27_3r239⟩
  · exact ⟨258,recov27_3r251⟩
  · exact ⟨289,recov27_3r255⟩
private theorem ab27_4:Sparse 16 27 12 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨278,recov27_4r27⟩
  · exact ⟨202,recov27_4r31⟩
  · exact ⟨271,recov27_4r47⟩
  · exact ⟨223,recov27_4r63⟩
  · exact ⟨183,recov27_4r71⟩
  · exact ⟨342,recov27_4r91⟩
  · exact ⟨296,recov27_4r103⟩
  · exact ⟨204,recov27_4r111⟩
  · exact ⟨305,recov27_4r127⟩
  · exact ⟨218,recov27_4r155⟩
  · exact ⟨255,recov27_4r159⟩
  · exact ⟨258,recov27_4r167⟩
  · exact ⟨286,recov27_4r191⟩
  · exact ⟨233,recov27_4r207⟩
  · exact ⟨275,recov27_4r223⟩
  · exact ⟨226,recov27_4r231⟩
  · exact ⟨397,recov27_4r239⟩
  · exact ⟨241,recov27_4r251⟩
  · exact ⟨264,recov27_4r255⟩
private theorem ab27_5:Sparse 16 27 13 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨264,recov27_5r27⟩
  · exact ⟨223,recov27_5r31⟩
  · exact ⟨247,recov27_5r47⟩
  · exact ⟨275,recov27_5r63⟩
  · exact ⟨283,recov27_5r71⟩
  · exact ⟨241,recov27_5r91⟩
  · exact ⟨234,recov27_5r103⟩
  · exact ⟨209,recov27_5r111⟩
  · exact ⟨272,recov27_5r127⟩
  · exact ⟨234,recov27_5r155⟩
  · exact ⟨217,recov27_5r159⟩
  · exact ⟨190,recov27_5r167⟩
  · exact ⟨222,recov27_5r191⟩
  · exact ⟨237,recov27_5r207⟩
  · exact ⟨234,recov27_5r223⟩
  · exact ⟨204,recov27_5r231⟩
  · exact ⟨302,recov27_5r239⟩
  · exact ⟨266,recov27_5r251⟩
  · exact ⟨263,recov27_5r255⟩
private theorem ab27_6:Sparse 16 27 14 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨272,recov27_6r27⟩
  · exact ⟨252,recov27_6r31⟩
  · exact ⟨258,recov27_6r47⟩
  · exact ⟨250,recov27_6r63⟩
  · exact ⟨217,recov27_6r71⟩
  · exact ⟨265,recov27_6r91⟩
  · exact ⟨339,recov27_6r103⟩
  · exact ⟨231,recov27_6r111⟩
  · exact ⟨247,recov27_6r127⟩
  · exact ⟨261,recov27_6r155⟩
  · exact ⟨253,recov27_6r159⟩
  · exact ⟨201,recov27_6r167⟩
  · exact ⟨220,recov27_6r191⟩
  · exact ⟨242,recov27_6r207⟩
  · exact ⟨215,recov27_6r223⟩
  · exact ⟨238,recov27_6r231⟩
  · exact ⟨231,recov27_6r239⟩
  · exact ⟨241,recov27_6r251⟩
  · exact ⟨320,recov27_6r255⟩
private theorem ab27_7:Sparse 16 27 15 1:=by
  intro k lt;have kz:k=0:=by omega
  subst k
  intro r rmem
  simp only [hard8,List.mem_cons,List.mem_nil_iff,or_false] at rmem
  rcases rmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨272,recov27_7r27⟩
  · exact ⟨192,recov27_7r31⟩
  · exact ⟨258,recov27_7r47⟩
  · exact ⟨192,recov27_7r63⟩
  · exact ⟨230,recov27_7r71⟩
  · exact ⟨244,recov27_7r91⟩
  · exact ⟨272,recov27_7r103⟩
  · exact ⟨263,recov27_7r111⟩
  · exact ⟨261,recov27_7r127⟩
  · exact ⟨239,recov27_7r155⟩
  · exact ⟨258,recov27_7r159⟩
  · exact ⟨246,recov27_7r167⟩
  · exact ⟨252,recov27_7r191⟩
  · exact ⟨260,recov27_7r207⟩
  · exact ⟨261,recov27_7r223⟩
  · exact ⟨204,recov27_7r231⟩
  · exact ⟨242,recov27_7r239⟩
  · exact ⟨261,recov27_7r251⟩
  · exact ⟨250,recov27_7r255⟩
theorem reaches28:ReachesBase (2^28):=
  sparse_floor (d:=16) (h:=27) (f:=8) (by decide) (by decide) (Sparse.join (Sparse.join (Sparse.join ab27_0 ab27_1) (Sparse.join ab27_2 ab27_3)) (Sparse.join (Sparse.join ab27_4 ab27_5) (Sparse.join ab27_6 ab27_7))) reaches27
end CollatzLib.CycleShape.Packed
