import CollatzLib.PoleExpansion
namespace CollatzLib.CycleShape.Pole
open MeasureTheory Set
open scoped Interval
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

private theorem u_pos {a b x:ℝ}(ap:0<a)(ab:a≤b)(mem:x∈[[a,b]]):0<x:=by
  rw [uIcc_of_le ab] at mem
  exact ap.trans_le mem.1

private noncomputable def term (n j:ℕ)(x:ℝ):ℝ:=
  (common n:ℝ)*(signedCoeff n j:ℝ)*x^(grade n j-1)

private theorem term_integrable (n j:ℕ){a b:ℝ}(ap:0<a)(ab:a≤b):
    IntervalIntegrable (term n j) volume a b :=by
  apply IntervalIntegrable.const_mul
  apply ContinuousOn.intervalIntegrable
  exact continuousOn_id.zpow₀ _ (fun x hm=>Or.inl (u_pos ap ab hm).ne')

private theorem term_sum_integrable (n:ℕ) {a b:ℝ}(ap:0<a)(ab:a≤b)(S:Finset ℕ):
    IntervalIntegrable (fun x=>∑j∈S,term n j x) volume a b:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | insert j S mem ih=>
    simpa only [Finset.sum_insert mem] using (term_integrable n j ap ab).add ih

private theorem integral_term_noncentral {n i k j:ℕ}
    (ip:0 < i)(ik:i≤k)(id:i∣12)(kd:k∣12)(hi:j≤16*n+1)(ne:j≠8*n):
    ∃z:ℤ,(∫x in (i:ℝ)..(k:ℝ),term n j x)=(z:ℝ):=by
  have ap:(0:ℝ) < i:=by exact_mod_cast ip
  have ab:(i:ℝ)≤k:=by exact_mod_cast ik
  have kp:0 < k:=Nat.lt_of_lt_of_le ip ik
  have not_: (0:ℝ)∉[[(i:ℝ),(k:ℝ)]]:=fun h=>(lt_irrefl (0:ℝ)) (u_pos ap ab h)
  have gn:grade n j≠0:=by unfold grade;omega
  have e:grade n j-1+1=grade n j:=by omega
  have q:=integral_zpow (a:=(i:ℝ)) (b:=(k:ℝ)) (n:=grade n j-1) (Or.inr ⟨by omega,not_⟩)
  obtain ⟨zi,ei⟩:=endpoint_integer ip id hi ne
  obtain ⟨zk,ek⟩:=endpoint_integer kp kd hi ne
  refine ⟨zk-zi,?_⟩
  unfold term
  rw [intervalIntegral.integral_const_mul,q,e]
  push_cast
  have cert:(↑(grade n j):ℝ)≠0:=by exact_mod_cast gn
  rw [←ei,←ek]
  field_simp [cert] <;> ring

private theorem sum_primitive (n:ℕ){i k:ℕ}(ip:0 < i)(ik:i≤k)(id:i∣12)(kd:k∣12)
    (S:Finset ℕ)(valid:∀j∈S,j≤16*n+1 ∧ j≠8*n):
    ∃z:ℤ,(∫x in (i:ℝ)..(k:ℝ), (∑j∈S,term n j x))=(z:ℝ):=by
  classical
  have ap:(0:ℝ) < i:=by exact_mod_cast ip
  have ab:(i:ℝ)≤k:=by exact_mod_cast ik
  induction S using Finset.induction_on with
  | empty=>exact ⟨0,by simp⟩
  | insert j S hj ih=>
    have r:=valid j (Finset.mem_insert_self _ _)
    obtain ⟨u,ue⟩:=integral_term_noncentral ip ik id kd r.1 r.2
    obtain ⟨v,ve⟩:=ih (fun l hl=>valid l (Finset.mem_insert_of_mem hl))
    refine ⟨u+v,?_⟩
    simp only [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add (term_integrable n j ap ab) (term_sum_integrable n ap ab S),ue,ve,Int.cast_add]

private theorem central_log (n:ℕ){i k:ℕ}(ip:0 < i)(ik:i≤k):
    (∫x in (i:ℝ)..(k:ℝ), term n (8*n) x)=(residue n:ℝ)*Real.log ((k:ℝ)/i):=by
  have ap:(0:ℝ) < i:=by exact_mod_cast ip
  have ab:(i:ℝ)≤k:=by exact_mod_cast ik
  have not_: (0:ℝ)∉[[(i:ℝ),(k:ℝ)]]:=fun h=>(lt_irrefl (0:ℝ)) (u_pos ap ab h)
  have dz:grade n (8*n)-1=(-1:ℤ):=by simp [grade]
  unfold term
  rw [intervalIntegral.integral_const_mul,dz]
  simp only [zpow_neg_one,integral_inv not_,residue,Int.cast_mul,Int.cast_natCast]

theorem area_log_integer (n:ℕ){i k:ℕ}(ip:0 < i)(ik:i≤k)(id:i∣12)(kd:k∣12):
    ∃z:ℤ,area n i k=(residue n:ℝ)*Real.log ((k:ℝ)/i)+z:=by
  classical
  have ap:(0:ℝ) < i:=by exact_mod_cast ip
  have ab:(i:ℝ)≤k:=by exact_mod_cast ik
  let R:=Finset.range (16*n+2)
  let S:=R.erase (8*n)
  have mid:8*n∈R:=Finset.mem_range.mpr (by omega)
  have span:=sum_primitive n ip ik id kd S (fun j jmem=>by
    obtain ⟨ne,hm⟩:=Finset.mem_erase.mp jmem
    have l:=Finset.mem_range.mp hm;exact ⟨by omega,ne⟩)
  obtain ⟨z,ze⟩:=span
  refine ⟨z,?_⟩
  calc
    area n i k = ∫x in (i:ℝ)..(k:ℝ), (term n (8*n) x+∑j∈S,term n j x) :=by
      unfold area;rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x xm
      change (common n:ℝ)*form n x=term n (8*n) x+∑j∈S,term n j x
      rw [integrand_expansion n (u_pos ap ab xm)]
      change _=term n (8*n) x+∑j∈R.erase (8*n),term n j x
      rw [Finset.mul_sum]
      have e:∑j∈R,(common n:ℝ)*((signedCoeff n j:ℝ)*x^(grade n j-1))=
          ∑j∈R,term n j x:=Finset.sum_congr rfl (fun j _=>by simp [term,mul_assoc])
      rw [e,←Finset.add_sum_erase _ _ mid]
    _ = _ :=by
      rw [intervalIntegral.integral_add (term_integrable n (8*n) ap ab) (term_sum_integrable n ap ab S),central_log n ip ik,ze]

theorem residue_strict_neg (n:ℕ):residue n<0:=by
  have sg:(-1:ℤ)^(8*n)=1:=by
    rw [show 8*n=2*(4*n) by omega,pow_mul];norm_num
  unfold residue signedCoeff
  rw [sg,one_mul]
  have d:(0:ℤ)<common n:=by exact_mod_cast Nat.lcmUpto_pos (8*n+1)
  have c:(0:ℤ)<(coeffPoly n).coeff (8*n):=by exact_mod_cast middle_coeff_pos n
  exact mul_neg_of_pos_of_neg d (neg_neg_of_pos c)

end CollatzLib.CycleShape.Pole
