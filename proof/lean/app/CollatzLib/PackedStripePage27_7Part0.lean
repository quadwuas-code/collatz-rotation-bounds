import CollatzLib.PackedSeed
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 120000
set_option maxHeartbeats 70000000
set_option exponentiation.threshold 2000000
theorem leaf_recov27_7r27:replay 27 272 (stripe 16 27 15 27)=[]:=by decide
theorem leaf_recov27_7r31:replay 27 192 (stripe 16 27 15 31)=[]:=by decide
theorem leaf_recov27_7r47:replay 27 258 (stripe 16 27 15 47)=[]:=by decide
theorem leaf_recov27_7r63:replay 27 192 (stripe 16 27 15 63)=[]:=by decide
end CollatzLib.CycleShape.Packed
