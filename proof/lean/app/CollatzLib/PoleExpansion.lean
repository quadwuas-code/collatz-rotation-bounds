import CollatzLib.PoleEndpoints
import CollatzLib.PoleKernel
namespace CollatzLib.CycleShape.Pole
open Polynomial MeasureTheory Set
open scoped Interval
noncomputable def form (n:ℕ)(x:ℝ):ℝ:=(kernel x)^(2*n)*(x-3)/x
noncomputable def area (n i j:ℕ):ℝ:=(common n:ℝ)*(∫x in (i:ℝ)..(j:ℝ),form n x)

theorem integrand_expansion (n:ℕ){x:ℝ}(xp:0< x):
    form n x=∑j∈Finset.range (16*n+2),(signedCoeff n j:ℝ)*x^(grade n j-1):=by
  have eq:=Polynomial.eval₂_eq_sum_range' (Nat.castRingHom ℝ) (p:=coeffPoly n)
    (n:=16*n+2) (by have :=degree_bound n;omega) (-x)
  have hpow: (x^4)^(2*n)=x^(8*n):=by rw [←pow_mul];congr 1;omega
  have e: form n x= -( (coeffPoly n).eval₂ (Nat.castRingHom ℝ) (-x)) / (x^(8*n)*x):=by
    let R:ℝ:=(x-2)^2*(x-3)^3*(x-4)^2*(5*x-12)
    have evalR:source.eval₂ (Nat.castRingHom ℝ) (-x)=R:=by
      let φ:Polynomial ℕ →+* ℝ:=Polynomial.eval₂RingHom (Nat.castRingHom ℝ) (-x)
      have fx:φ X= -x:=by simp [φ]
      change φ ((X+2)^2*(X+3)^3*(X+4)^2*(5*X+12))=R
      have fnum(k:ℕ):φ (k:Polynomial ℕ)=(k:ℝ):=map_natCast φ k
      have f2:φ 2=2:=fnum 2
      have f3:φ 3=3:=fnum 3
      have f4:φ 4=4:=fnum 4
      have f5:φ 5=5:=fnum 5
      have f12:φ 12=12:=fnum 12
      simp only [map_mul,map_pow,map_add,fx,f2,f3,f4,f5,f12,R]
      ring
    rw [coeffPoly,Polynomial.eval₂_mul,Polynomial.eval₂_pow,evalR]
    change (R/x^4)^(2*n)*(x-3)/x=_
    rw [div_pow,hpow]
    simp [Polynomial.eval₂_add] <;> field_simp [xp.ne'] <;> ring
  rw [e,eq,←Finset.sum_neg_distrib]
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro j _
  unfold grade signedCoeff
  change _=(_ : ℝ)*x^((j:ℤ)-(8*n:ℕ)-1)
  rw [zpow_sub₀ xp.ne',zpow_sub₀ xp.ne',zpow_one,zpow_natCast,zpow_natCast]
  push_cast
  have negx:(-x)^j=(-1:ℝ)^j*x^j:=by rw [←mul_pow];norm_num
  rw [negx]
  field_simp [xp.ne'] <;> ring


end CollatzLib.CycleShape.Pole
