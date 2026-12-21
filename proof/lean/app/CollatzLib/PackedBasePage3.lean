import CollatzLib.PackedSeed
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2000000
theorem basePage13:replay 13 107 (seed 13 13 1)=[]:=by decide
theorem basePage14:replay 14 92 (seed 14 14 1)=[]:=by decide
theorem basePage15:replay 15 154 (seed 15 15 1)=[]:=by decide
theorem basePage16:replay 16 128 (seed 16 16 1)=[]:=by decide
end CollatzLib.CycleShape.Packed
