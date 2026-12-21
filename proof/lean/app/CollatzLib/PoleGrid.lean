import Mathlib
namespace CollatzLib.CycleShape.Pole
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def cap (s k h:ℕ):ℕ:=max (s*k-h) (h-s*k)+(s:ℕ)
-- The extra s covers a whole grid cell. Use a 1/512 grid and this
-- simpler one-sided triangle bound rather than exact endpoint maxima.
theorem caps_ok:((List.range 1025).all (fun i=>
  let k:=1024+i
  decide (288*(cap 1 k 1024)^2*(cap 1 k 1536)^3*(cap 1 k 2048)^2*(cap 5 k 6144) ≤ 512^4*k^4)))=true:=by decide

end CollatzLib.CycleShape.Pole
