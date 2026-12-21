import CollatzLib.PackedSeed
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 120000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2000000
theorem basePage9:replay 9 84 (seed 9 9 1)=[]:=by decide
theorem basePage10:replay 10 84 (seed 10 10 1)=[]:=by decide
theorem basePage11:replay 11 88 (seed 11 11 1)=[]:=by decide
theorem basePage12:replay 12 77 (seed 12 12 1)=[]:=by decide
end CollatzLib.CycleShape.Packed
