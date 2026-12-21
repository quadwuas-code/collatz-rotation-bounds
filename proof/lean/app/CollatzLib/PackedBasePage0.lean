import CollatzLib.PackedSeed
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2000000
theorem basePage1:replay 1 5 (seed 1 1 1)=[]:=by decide
theorem basePage2:replay 2 10 (seed 2 2 1)=[]:=by decide
theorem basePage3:replay 3 8 (seed 3 3 1)=[]:=by decide
theorem basePage4:replay 4 65 (seed 4 4 1)=[]:=by decide
end CollatzLib.CycleShape.Packed
