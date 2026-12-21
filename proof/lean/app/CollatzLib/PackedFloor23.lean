import CollatzLib.PackedBasin
import CollatzLib.PackedFloor22
import CollatzLib.PackedPage22_0
import CollatzLib.PackedPage22_1
import CollatzLib.PackedPage22_2
import CollatzLib.PackedPage22_3
import CollatzLib.PackedPage22_4
import CollatzLib.PackedPage22_5
import CollatzLib.PackedPage22_6
import CollatzLib.PackedPage22_7
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
private theorem ab22_0:Dense 16 22 64 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨123,recov22_0b64⟩
  by_cases e:k=1
  · subst k;exact ⟨143,recov22_0b65⟩
  by_cases e:k=2
  · subst k;exact ⟨157,recov22_0b66⟩
  by_cases e:k=3
  · subst k;exact ⟨150,recov22_0b67⟩
  by_cases e:k=4
  · subst k;exact ⟨173,recov22_0b68⟩
  by_cases e:k=5
  · subst k;exact ⟨170,recov22_0b69⟩
  by_cases e:k=6
  · subst k;exact ⟨164,recov22_0b70⟩
  have e:k=7:=by omega
  subst k;exact ⟨167,recov22_0b71⟩
private theorem ab22_1:Dense 16 22 72 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨151,recov22_1b72⟩
  by_cases e:k=1
  · subst k;exact ⟨159,recov22_1b73⟩
  by_cases e:k=2
  · subst k;exact ⟨150,recov22_1b74⟩
  by_cases e:k=3
  · subst k;exact ⟨173,recov22_1b75⟩
  by_cases e:k=4
  · subst k;exact ⟨180,recov22_1b76⟩
  by_cases e:k=5
  · subst k;exact ⟨177,recov22_1b77⟩
  by_cases e:k=6
  · subst k;exact ⟨181,recov22_1b78⟩
  have e:k=7:=by omega
  subst k;exact ⟨188,recov22_1b79⟩
private theorem ab22_2:Dense 16 22 80 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨183,recov22_2b80⟩
  by_cases e:k=1
  · subst k;exact ⟨178,recov22_2b81⟩
  by_cases e:k=2
  · subst k;exact ⟨153,recov22_2b82⟩
  by_cases e:k=3
  · subst k;exact ⟨156,recov22_2b83⟩
  by_cases e:k=4
  · subst k;exact ⟨166,recov22_2b84⟩
  by_cases e:k=5
  · subst k;exact ⟨164,recov22_2b85⟩
  by_cases e:k=6
  · subst k;exact ⟨228,recov22_2b86⟩
  have e:k=7:=by omega
  subst k;exact ⟨178,recov22_2b87⟩
private theorem ab22_3:Dense 16 22 88 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨204,recov22_3b88⟩
  by_cases e:k=1
  · subst k;exact ⟨182,recov22_3b89⟩
  by_cases e:k=2
  · subst k;exact ⟨180,recov22_3b90⟩
  by_cases e:k=3
  · subst k;exact ⟨175,recov22_3b91⟩
  by_cases e:k=4
  · subst k;exact ⟨212,recov22_3b92⟩
  by_cases e:k=5
  · subst k;exact ⟨185,recov22_3b93⟩
  by_cases e:k=6
  · subst k;exact ⟨223,recov22_3b94⟩
  have e:k=7:=by omega
  subst k;exact ⟨191,recov22_3b95⟩
private theorem ab22_4:Dense 16 22 96 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨188,recov22_4b96⟩
  by_cases e:k=1
  · subst k;exact ⟨161,recov22_4b97⟩
  by_cases e:k=2
  · subst k;exact ⟨175,recov22_4b98⟩
  by_cases e:k=3
  · subst k;exact ⟨201,recov22_4b99⟩
  by_cases e:k=4
  · subst k;exact ⟨175,recov22_4b100⟩
  by_cases e:k=5
  · subst k;exact ⟨304,recov22_4b101⟩
  by_cases e:k=6
  · subst k;exact ⟨196,recov22_4b102⟩
  have e:k=7:=by omega
  subst k;exact ⟨169,recov22_4b103⟩
private theorem ab22_5:Dense 16 22 104 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨183,recov22_5b104⟩
  by_cases e:k=1
  · subst k;exact ⟨183,recov22_5b105⟩
  by_cases e:k=2
  · subst k;exact ⟨172,recov22_5b106⟩
  by_cases e:k=3
  · subst k;exact ⟨185,recov22_5b107⟩
  by_cases e:k=4
  · subst k;exact ⟨180,recov22_5b108⟩
  by_cases e:k=5
  · subst k;exact ⟨217,recov22_5b109⟩
  by_cases e:k=6
  · subst k;exact ⟨172,recov22_5b110⟩
  have e:k=7:=by omega
  subst k;exact ⟨220,recov22_5b111⟩
private theorem ab22_6:Dense 16 22 112 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨172,recov22_6b112⟩
  by_cases e:k=1
  · subst k;exact ⟨220,recov22_6b113⟩
  by_cases e:k=2
  · subst k;exact ⟨206,recov22_6b114⟩
  by_cases e:k=3
  · subst k;exact ⟨230,recov22_6b115⟩
  by_cases e:k=4
  · subst k;exact ⟨180,recov22_6b116⟩
  by_cases e:k=5
  · subst k;exact ⟨206,recov22_6b117⟩
  by_cases e:k=6
  · subst k;exact ⟨184,recov22_6b118⟩
  have e:k=7:=by omega
  subst k;exact ⟨195,recov22_6b119⟩
private theorem ab22_7:Dense 16 22 120 8:=by
  intro k lt
  by_cases e:k=0
  · subst k;exact ⟨182,recov22_7b120⟩
  by_cases e:k=1
  · subst k;exact ⟨177,recov22_7b121⟩
  by_cases e:k=2
  · subst k;exact ⟨195,recov22_7b122⟩
  by_cases e:k=3
  · subst k;exact ⟨247,recov22_7b123⟩
  by_cases e:k=4
  · subst k;exact ⟨165,recov22_7b124⟩
  by_cases e:k=5
  · subst k;exact ⟨187,recov22_7b125⟩
  by_cases e:k=6
  · subst k;exact ⟨152,recov22_7b126⟩
  have e:k=7:=by omega
  subst k;exact ⟨209,recov22_7b127⟩
theorem reaches23:ReachesBase (2^23):=
  dense_floor (d:=16) (h:=22) (f:=64) (by decide) (Dense.join (Dense.join (Dense.join ab22_0 ab22_1) (Dense.join ab22_2 ab22_3)) (Dense.join (Dense.join ab22_4 ab22_5) (Dense.join ab22_6 ab22_7))) reaches22
end CollatzLib.CycleShape.Packed
