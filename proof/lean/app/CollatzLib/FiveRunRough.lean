import CollatzLib.FiveRunNormalize
namespace CollatzLib.CycleShape.FiveRuns
/-- Largest positive divisor supported on primes other than 2 and 3.
For the inequalities below it suffices that each selected factor divides
its term and is coprime to six; no factorization computation is used. -/
theorem rough_le {f n t:Nat}(tp:0<t)(cop:f.Coprime 6)(fac:f∣3^n*t ∨ f∣2^n*t):
    f≤t:=by
  have h2:f.Coprime 2:=cop.of_dvd_right (by decide:2∣6)
  have h3:f.Coprime 3:=cop.of_dvd_right (by decide:3∣6)
  rcases fac with h|h
  · exact Nat.le_of_dvd tp ((h3.pow_right n).dvd_of_dvd_mul_left h)
  · exact Nat.le_of_dvd tp ((h2.pow_right n).dvd_of_dvd_mul_left h)

theorem all_roughs {l f k g h u r s t z:Nat}(gp:0<g)(hp:0<h)(up:0<u)
    (rc:r.Coprime 6)(sc:s.Coprime 6)(tc:t.Coprime 6)(zc:z.Coprime 6)
    (rd:r∣3^l*g)(sd:s∣2^f*h)(td:t∣u)(zd:z∣2^k*u):
    r*s*t*z≤g*h*u^2:=by
  have rx:=rough_le gp rc (Or.inl rd)
  have sx:=rough_le hp sc (Or.inr sd)
  have tx:=Nat.le_of_dvd up td
  have zx:=rough_le up zc (Or.inr zd)
  calc r*s*t*z≤g*h*u*u:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul rx sx) tx) zx
       _=g*h*u^2:=by ring
end CollatzLib.CycleShape.FiveRuns
