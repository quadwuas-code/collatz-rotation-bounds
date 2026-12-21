import Mathlib
namespace CollatzLib.CycleShape.Pole
open Polynomial
noncomputable def source:Polynomial ℕ:=(X+2)^2*(X+3)^3*(X+4)^2*(5*X+12)
noncomputable def coeffPoly(n:ℕ):Polynomial ℕ:=(X+3)*source^(2*n)
noncomputable def scaled:Polynomial ℕ:=
  1+35*X+531*X^2+4561*X^3+24260*X^4+81828*X^5+170928*X^6+202176*X^7+103680*X^8

private theorem source_scale:source.comp (C 12*X)=C (12^4)*scaled:=by
  simp [source,scaled,Polynomial.add_comp,Polynomial.mul_comp,Polynomial.pow_comp]
  ring

theorem negative_clears (n j:ℕ)(le:j ≤ 8*n):
    12^(8*n-j)∣(coeffPoly n).coeff j:=by
  have eq:(coeffPoly n).comp (C 12*X)=C (12^(8*n))*((C 12*X+3)*scaled^(2*n)):=by
    rw [coeffPoly,Polynomial.mul_comp,Polynomial.add_comp,Polynomial.X_comp,Polynomial.pow_comp,source_scale,mul_pow,←map_pow,←pow_mul]
    rw [show 4*(2*n)=8*n by omega]
    have h3:(3:Polynomial ℕ).comp (C 12*X)=3:=by
      have c:(C (3:ℕ):Polynomial ℕ)=3:=by norm_num
      rw [←c,Polynomial.C_comp]
    rw [h3];ring
  have h:=congrArg (fun w:Polynomial ℕ=>w.coeff j) eq
  simp only [Polynomial.comp_C_mul_X_coeff,Polynomial.coeff_C_mul] at h
  refine ⟨((C 12*X+3)*scaled^(2*n)).coeff j,?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide:0< 12) (n:=j))
  rw [h]
  have un:(12:ℕ)^(8*n)=12^(8*n-j)*12^j:=by rw [←pow_add,Nat.sub_add_cancel le]
  rw [un];ring

theorem degree_bound (n:ℕ):(coeffPoly n).natDegree ≤ 16*n+1:=by
  have lo:(X+3:Polynomial ℕ).natDegree ≤ 1:=by compute_degree
  have d:source.natDegree ≤ 8:=by unfold source;compute_degree
  have p:(source^(2*n)).natDegree ≤ 2*n*source.natDegree:=Polynomial.natDegree_pow_le
  have z:((X+3:Polynomial ℕ)*source^(2*n)).natDegree ≤
      (X+3:Polynomial ℕ).natDegree+(source^(2*n)).natDegree:=Polynomial.natDegree_mul_le
  change ((X+3:Polynomial ℕ)*source^(2*n)).natDegree ≤ 16*n+1
  nlinarith only [Nat.mul_le_mul_left (2*n) d,lo,p,z]

theorem coeff_bound (n j:ℕ)(jle:j ≤ 16*n+1):(coeffPoly n).coeff j ≤ 4*244800^(2*n):=by
  have eq:=Polynomial.eval₂_eq_sum_range' (RingHom.id ℕ) (p:=coeffPoly n) (n:=16*n+2)
    (by have :=degree_bound n;omega) 1
  simp only [RingHom.id_apply,one_pow,mul_one] at eq
  have small :=Finset.single_le_sum (f:=fun i=>(coeffPoly n).coeff i) (fun _ _=>Nat.zero_le _)
    (Finset.mem_range.mpr (by omega:j< 16*n+2))
  rw [←eq] at small
  simpa [coeffPoly,source] using small

end CollatzLib.CycleShape.Pole
namespace CollatzLib.CycleShape.Pole
open Polynomial
private theorem coeff_pos_prod {f g:Polynomial ℕ}{i j:ℕ}(fp:0< f.coeff i)(gp:0< g.coeff j):
    0< (f*g).coeff (i+j):=by
  rw [Polynomial.coeff_mul]
  apply (Nat.mul_pos fp gp).trans_le
  apply Finset.single_le_sum (f:=fun z:ℕ×ℕ=>f.coeff z.1*g.coeff z.2) (a:=(i,j))
  · intro _ _;omega
  · simp

theorem middle_coeff_pos (n:ℕ):0< (coeffPoly n).coeff (8*n):=by
  have ex:source=(C 20736 + C 60480*X + C 76464*X^2 + C 54732*X^3 + C 24260*X^4 +
      C 6819*X^5 + C 1187*X^6 + C 117*X^7 + C 5*X^8):=by
    unfold source;norm_num;ring
  have h4:0< source.coeff 4:=by rw [ex];norm_num [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow]
  have h(k:ℕ):0< (source^k).coeff (4*k):=by
    induction k with
    | zero=>simp
    | succ k ih=>rw [pow_succ,Nat.mul_succ];exact coeff_pos_prod ih h4
  have e:=coeff_pos_prod (f:=(X+3:Polynomial ℕ)) (i:=0) (by norm_num) (h (2*n))
  simpa only [coeffPoly,zero_add,show 4*(2*n)=8*n by omega] using e
end CollatzLib.CycleShape.Pole
