import CollatzLib.SixApplyContent
import CollatzLib.FiveRunSigns
import CollatzLib.WindowGlue
namespace CollatzLib.CycleShape.FiveRuns.Window

theorem panel_odd_quotient (p:Panel):p.q.natAbs.Coprime 2:=by
  apply Nat.Coprime.symm
  apply (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
  intro div
  have d:(2:ℤ)∣p.q:=Int.ofNat_dvd_left.mpr div
  have sum:(2:ℤ)∣2^p.dy*(p.Y:ℤ)-2^p.dx*(p.X:ℤ):=p.qspec.2 ▸ dvd_mul_of_dvd_right d _
  have xodd:p.X%2=1:=(hop_bridge p.len p.x p.ox).2.2.1
  have yodd:p.Y%2=1:=(hop_bridge p.len p.y p.oy).2.2.1
  rcases p.extras with ⟨x,y⟩|⟨x,y⟩
  · rw [x,pow_zero,one_mul] at sum
    obtain ⟨u,ut⟩:=(dvd_mul_of_dvd_left (dvd_pow_self (2:ℤ) y.ne') (p.Y:ℤ))
    obtain ⟨v,vt⟩:=sum
    have dv:(2:ℤ)∣(p.X:ℤ):=⟨u-v,by linarith⟩
    have dv':2∣p.X:=by exact_mod_cast dv
    omega
  · rw [y,pow_zero,one_mul] at sum
    obtain ⟨u,ut⟩:=(dvd_mul_of_dvd_left (dvd_pow_self (2:ℤ) x.ne') (p.X:ℤ))
    obtain ⟨v,vt⟩:=sum
    have dv:(2:ℤ)∣(p.Y:ℤ):=⟨u+v,by linarith⟩
    have dv':2∣p.Y:=by exact_mod_cast dv
    omega

def whole {ι:Type*}[Fintype ι](v:ι→ℤ):Nat:=Finset.univ.gcd fun i=>(v i).natAbs
def prim {ι:Type*}[Fintype ι](v:ι→ℤ)(i:ι):ℤ:=
  signedMagnitude (v i) ((v i).natAbs/whole v)
theorem whole_dvd {ι:Type*}[Fintype ι](v:ι→ℤ)(i:ι):whole v∣(v i).natAbs:=Finset.gcd_dvd (Finset.mem_univ _)
theorem whole_scales {ι:Type*}[Fintype ι](v:ι→ℤ)(i:ι):(whole v:ℤ)*prim v i=v i:=signed_scale (whole_dvd v i)
theorem abs_scales {ι:Type*}[Fintype ι](v:ι→ℤ)(i:ι):whole v*(prim v i).natAbs=(v i).natAbs:=by
  rw [prim,signed_mag_abs];exact Nat.mul_div_cancel' (whole_dvd v i)
theorem prim_gcd {ι:Type*}[Fintype ι](v:ι→ℤ)(i:ι)(np:0 < (v i).natAbs):
    0 < whole v ∧ whole (prim v)=1:=by
  have dp:0 < whole v:=by by_contra! bad;have t:=abs_scales v i;rw [Nat.eq_zero_of_le_zero bad,Nat.zero_mul] at t;omega
  refine ⟨dp,Nat.eq_of_mul_eq_mul_left dp ?_⟩
  calc whole v*whole (prim v)=Finset.univ.gcd (fun j=>whole v*(prim v j).natAbs):=by
        rw [Finset.gcd_mul_left];simp [whole]
       _=whole v:=by simp_rw [abs_scales];rfl
       _=whole v*1:=by simp
theorem prim_sum {ι:Type*}[Fintype ι](v:ι→ℤ)(dp:0 < whole v)(tot:∑i,v i=0):∑i,prim v i=0:=by
  have h:(whole v:ℤ)*(∑i,prim v i)=0:=by rw [Finset.mul_sum];simp only [whole_scales];exact tot
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast dp.ne')
theorem Selection.scale {l:List ℤ}{k:Nat}{z:ℤ}(h:Selection l k z)(d:ℤ):
    Selection (l.map (fun x=>d*x)) k (d*z):=by
  induction h with
  | nil=>simp only [List.map_nil,mul_zero];exact .nil
  | skip p a ih=>exact .skip ih _
  | take p a ih=>rw [mul_add];exact .take ih _
theorem clean_descends {l:List ℤ}(d:ℤ)(clean:Clean (l.map (fun x=>d*x))):Clean l:=by
  intro k kp sel
  apply clean k kp
  simpa using sel.scale d

theorem prim_tail {n:Nat}(v:Fin (n+1)→ℤ)(clean:Clean (List.ofFn (fun i:Fin n=>v i.succ))):
    Clean (List.ofFn (fun i:Fin n=>prim v i.succ)):=by
  apply clean_descends (whole v:ℤ)
  simpa [List.map_ofFn,Function.comp_def,whole_scales] using clean

end CollatzLib.CycleShape.FiveRuns.Window
