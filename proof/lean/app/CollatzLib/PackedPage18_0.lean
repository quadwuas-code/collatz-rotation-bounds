import CollatzLib.PackedSeed
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 120000
set_option maxHeartbeats 70000000
set_option exponentiation.threshold 2000000
theorem recov18_0b4:replay 18 164 (seed 16 18 4)=[]:=by decide
theorem recov18_0b5:replay 18 174 (seed 16 18 5)=[]:=by decide
theorem recov18_0b6:replay 18 168 (seed 16 18 6)=[]:=by decide
theorem recov18_0b7:replay 18 176 (seed 16 18 7)=[]:=by decide
end CollatzLib.CycleShape.Packed
