import CollatzLib.WindowGlue
import CollatzLib.WindowOrder
namespace CollatzLib.CycleShape.FiveRuns.Window
theorem guard_factors {L t q:Nat}(lp:0 < L)(tp:0 < t)(cop:q.Coprime 3)
    (good:¬(3:ℤ)^L∣2^t-1):
    ¬(3:ℤ)^L∣(q:ℤ) ∧ ¬(3:ℤ)^L∣-((2:ℤ)^t*q) ∧ ¬(3:ℤ)^L∣(q:ℤ)-2^t*q:=by
  have q3:¬3∣q:=(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp cop.symm
  have q2:(2^t*q).Coprime 3:=((by decide:Nat.Coprime 2 3).pow_left t).mul_left cop
  have q23:¬3∣2^t*q:=(Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp q2.symm
  have dvd:3∣(3:Nat)^L:=dvd_pow_self _ lp.ne'
  constructor
  · intro h;have hh:(3:Nat)^L∣q:=by exact_mod_cast h
    exact q3 (dvd.trans hh)
  constructor
  · intro h;have hh:(3:Nat)^L∣2^t*q:=by exact_mod_cast dvd_neg.mp h
    exact q23 (dvd.trans hh)
  · intro h;apply good
    have hm:(3:ℤ)^L∣(((2:ℤ)^t-1)*q):=by
      have v:=dvd_neg.mpr h
      rw [show -((q:ℤ)-2^t*q)=(2^t-1)*q by ring] at v;exact v
    have pos:1 ≤ (2:Nat)^t:=Nat.two_pow_pos _
    have zn:(((2:Nat)^t-1:Nat):ℤ)=(2:ℤ)^t-1:=by rw [Nat.cast_sub pos];push_cast;rfl
    have n:(3:Nat)^L∣((2:Nat)^t-1)*q:=by exact_mod_cast (show (3:ℤ)^L∣(((2:Nat)^t-1:Nat):ℤ)*q by rw [zn];exact hm)
    have cv:(3^L).Coprime q:=cop.symm.pow_left _
    have pr:(3:Nat)^L∣(2:Nat)^t-1:=cv.dvd_of_dvd_mul_right n
    rw [←zn];exact_mod_cast pr

theorem panel_glue {xs:List ℤ}{L t q a:Nat}(old:Clean xs)(lp:0 < L)(tp:0 < t)
    (cop:q.Coprime 3)(cap:t ≤ 2*a)(long:6*a < (3:Nat)^L):
    Clean ((q:ℤ)::(-((2:ℤ)^t*q))::xs.map (fun z=>(3:ℤ)^L*z)):=by
  obtain ⟨l,r,lr⟩:=guard_factors lp tp cop (admissible lp tp cap long)
  exact glue old (by positivity) l r (by simpa only [sub_eq_add_neg] using lr)
end CollatzLib.CycleShape.FiveRuns.Window
