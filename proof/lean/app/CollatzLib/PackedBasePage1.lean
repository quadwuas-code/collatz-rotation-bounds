import CollatzLib.PackedSeed
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2000000
theorem basePage5:replay 5 60 (seed 5 5 1)=[]:=by decide
theorem basePage6:replay 6 53 (seed 6 6 1)=[]:=by decide
theorem basePage7:replay 7 45 (seed 7 7 1)=[]:=by decide
theorem basePage8:replay 8 41 (seed 8 8 1)=[]:=by decide
end CollatzLib.CycleShape.Packed
