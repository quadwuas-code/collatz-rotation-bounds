import CollatzLib.PackedSeed
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 120000
set_option maxHeartbeats 70000000
set_option exponentiation.threshold 2000000
theorem recov17_0b2:replay 17 122 (seed 16 17 2)=[]:=by decide
theorem recov17_0b3:replay 17 127 (seed 16 17 3)=[]:=by decide
end CollatzLib.CycleShape.Packed
