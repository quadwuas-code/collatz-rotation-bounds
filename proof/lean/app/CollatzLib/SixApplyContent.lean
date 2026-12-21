import CollatzLib.FiveRunRough
namespace CollatzLib.CycleShape.FiveRuns.Window
/-- If a raw tuple contains an odd term and a term whose smooth multiplier
is purely dyadic, its full common divisor is already paid in the raw
coefficient product. The dyadic term itself need not be coprime to 3:
its coefficient can be a folded positive multiple of 2^p-1. -/
theorem full_content_paid {ι:Type*}[Fintype ι][DecidableEq ι]
    (j:ι)(d:Nat)(d2:d.Coprime 2)(q v u w r:ι→Nat)
    (positive:∀i,0 < v i)(divide:∀i,d*q i=2^u i*3^w i*v i)
    (pure:w j=0)(rough:∀i,(r i).Coprime 6 ∧ r i∣q i):
    d*(∏i,r i)≤∏i,v i:=by
  have pay (i:ι):r i≤v i:=by
    have cop:=(rough i).1
    have d2i:((r i).Coprime 2):=cop.of_dvd_right (by decide:2∣6)
    have d3i:((r i).Coprime 3):=cop.of_dvd_right (by decide:3∣6)
    have div:r i∣d*q i:=dvd_mul_of_dvd_right (rough i).2 d
    rw [divide i] at div
    exact Nat.le_of_dvd (positive i) (((d2i.pow_right _).mul_right (d3i.pow_right _)).dvd_of_dvd_mul_left div)
  have core:d*r j≤v j:=by
    have cp:(d*r j).Coprime 2:=d2.mul_left ((rough j).1.of_dvd_right (by decide:2∣6))
    have dv:d*r j∣d*q j:=Nat.mul_dvd_mul_left d (rough j).2
    rw [divide j,pure,pow_zero,mul_one] at dv
    exact Nat.le_of_dvd (positive j) ((cp.pow_right _).dvd_of_dvd_mul_left dv)
  have jr:j∈(Finset.univ:Finset ι):=Finset.mem_univ _
  rw [←Finset.mul_prod_erase _ r jr,←Finset.mul_prod_erase _ v jr,←Nat.mul_assoc]
  exact Nat.mul_le_mul core (Finset.prod_le_prod' fun i _=>pay i)

/-- The whole common divisor, including its 3-primary part, cancels with
no polynomial loss and hence no decrease in the exponent saving. -/
theorem full_content_gap {a d H V v:Nat}(dp:0 < d)(vp:0 < v)(paid:d*v≤V)
    (saving:2^a*V^1000 < (d*H)^1000)(cap:H≤2^(10*a)):
    2^a < H^1000 ∧ v^10000 < H^9999:=by
  apply effective_height_gap vp _ cap
  apply (Nat.mul_lt_mul_left (Nat.pow_pos dp (n:=1000))).mp
  calc d^1000*(2^a*v^1000)=2^a*(d*v)^1000:=by rw [mul_pow];ring
       _ ≤ 2^a*V^1000:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left paid _)
       _ < (d*H)^1000:=saving
       _ = d^1000*H^1000:=mul_pow ..
end CollatzLib.CycleShape.FiveRuns.Window
