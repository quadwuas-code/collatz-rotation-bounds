import CollatzLib.PackedSeed
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 120000
set_option maxHeartbeats 70000000
set_option exponentiation.threshold 2000000
theorem leaf_recov27_5r27:replay 27 264 (stripe 16 27 13 27)=[]:=by decide
theorem leaf_recov27_5r31:replay 27 223 (stripe 16 27 13 31)=[]:=by decide
theorem leaf_recov27_5r47:replay 27 247 (stripe 16 27 13 47)=[]:=by decide
theorem leaf_recov27_5r63:replay 27 275 (stripe 16 27 13 63)=[]:=by decide
end CollatzLib.CycleShape.Packed
