import CollatzLib.SixApplyPrimitive
import CollatzLib.FiveRunClean
import CollatzLib.FiveRunExp
namespace CollatzLib.CycleShape.FiveRuns.Window
open Collatz RankRate
/-- The odd/common coefficient is intentionally signed; all dyadic and
triadic factors are explicitly accounted for. -/
structure Mon where
  tw : Nat
  th : Nat
  coef : ℤ
deriving Inhabited
namespace Mon
def val (t:Mon):ℤ:=(2:ℤ)^t.tw*3^t.th*t.coef
def size (t:Mon):Nat:=t.coef.natAbs
theorem abs_eq (t:Mon):t.val.natAbs=2^t.tw*3^t.th*t.size:=by
  simp only [val,size,Int.natAbs_mul,Int.natAbs_pow];rfl
def scale (u v:Nat)(t:Mon):Mon:=⟨u+t.tw,v+t.th,t.coef⟩
@[simp] theorem scale_val (u v:Nat)(t:Mon):(scale u v t).val=(2:ℤ)^u*3^v*t.val:=by
  simp only [scale,val,pow_add];ring
@[simp] theorem scale_size (u v:Nat)(t:Mon):(scale u v t).size=t.size:=rfl
theorem height_val (t:Mon)(pos:0 < t.size):
    height t.val.natAbs=t.tw+alpha*t.th+height t.size:=by
  rw [abs_eq,Nat.mul_assoc,height_pow2 (Nat.mul_pos (Nat.pow_pos (by decide)) pos),height_mul (Nat.pow_pos (by decide)) pos,height_pow (by decide)]
  have t3:height 3=alpha:=rfl
  rw [t3];ring
end Mon

def bundle (dx dy u split:Nat):List Mon:=
  if split=0 then [⟨0,0,((2:ℤ)^dx-2^dy)*(u:ℤ)⟩]
  else [⟨dy,0,-(u:ℤ)⟩,⟨dx,0,(u:ℤ)⟩]
def factors (xs:List Mon):Nat:=(xs.map Mon.size).prod
def values (xs:List Mon):List ℤ:=xs.map Mon.val
theorem bundle_sum (dx dy u split:Nat):(values (bundle dx dy u split)).sum=((2:ℤ)^dx-2^dy)*u:=by
  by_cases z:split=0 <;> simp [values,bundle,z,Mon.val] <;> ring
theorem bundle_length (dx dy u split:Nat):(bundle dx dy u split).length=(if split=0 then 1 else 2):=by
  by_cases z:split=0 <;> simp [bundle,z]
theorem scale_values (u v:Nat)(xs:List Mon):
    values (xs.map (Mon.scale u v))=(values xs).map (fun z=>(2:ℤ)^u*3^v*z):=by
  simp [values,List.map_map,Function.comp_def]
theorem scale_factors (u v:Nat)(xs:List Mon):factors (xs.map (Mon.scale u v))=factors xs:=by
  simp [factors,List.map_map,Function.comp_def]
theorem sum_scaled (c:ℤ)(xs:List ℤ):(xs.map (fun z=>c*z)).sum=c*xs.sum:=by
  induction xs with
  | nil=>simp
  | cons x xs ih=>simp only [List.map_cons,List.sum_cons,ih,mul_add]
theorem folded_clean {E F:ℤ}{xs:List ℤ}(hp:Clean (E::F::xs)):Clean ((E+F)::xs):=by
  intro k kp sel
  rcases split_front sel with rest|⟨i,z,rest,ki,eq⟩
  · exact hp _ kp (.skip (.skip rest _) _)
  · have a:Selection (E::F::xs) (i+1+1) (E+(F+z)):=.take (.take rest F) E
    have zero:E+(F+z)=0:=by omega
    exact hp _ (by omega) (zero ▸ a)

theorem initial_three {A B E F:ℤ}(tot:A+E+F=B)(bne:B≠0)(ane:A≠0)(ad:(3:ℤ)∣A)
    (e:¬(3:ℤ)∣E)(f:¬(3:ℤ)∣F)(ef:E+F≠0):Clean [E,F,A]:=by
  have ne {x:ℤ}(h:¬(3:ℤ)∣x):x≠0:=by intro eq;apply h;rw [eq];exact dvd_zero _
  have add {x:ℤ}(h:¬(3:ℤ)∣x):x+A≠0:=by
    intro eq;apply h;rw [show x= -A by omega];exact dvd_neg.mpr ad
  exact clean_three (ne e) (ne f) ane ef (add e) (add f) (by omega)

end CollatzLib.CycleShape.FiveRuns.Window
