import CollatzLib.PackedSeed
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 120000
set_option maxHeartbeats 70000000
set_option exponentiation.threshold 2000000
theorem leaf_recov27_6r27:replay 27 272 (stripe 16 27 14 27)=[]:=by decide
theorem leaf_recov27_6r31:replay 27 252 (stripe 16 27 14 31)=[]:=by decide
theorem leaf_recov27_6r47:replay 27 258 (stripe 16 27 14 47)=[]:=by decide
theorem leaf_recov27_6r63:replay 27 250 (stripe 16 27 14 63)=[]:=by decide
end CollatzLib.CycleShape.Packed
