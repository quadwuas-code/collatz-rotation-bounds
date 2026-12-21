import CollatzLib.OddProfile
namespace CollatzLib.CycleShape

/-- Integer moment majorant using weights 3 for a further even letter
and 5 for a further odd letter. The compulsory first odd letter is not
included in m. -/
theorem badWord_tilt {m d : ℕ} (le:d≤m) :
    (3^(m-d)*5^d)*badWordCount m d≤8^m := by
  unfold badWordCount chooseFold
  rw [Finset.mul_sum,show (8:ℕ)=5+3 by decide,add_pow]
  apply Finset.sum_le_sum;intro j hj
  have jm:=Finset.mem_range.mp hj
  by_cases hi:d<j+1
  · simp only [hi,ite_true,mul_one,Nat.cast_id]
    have c : 3^(m-d)*5^d≤5^j*3^(m-j) := by
      rw [show m-d=(m-j)+(j-d) by omega,pow_add]
      have pow:=Nat.pow_le_pow_left (by decide : 3≤5) (j-d)
      have eq : 5^d*5^(j-d)=5^j := by rw [←pow_add,Nat.add_sub_of_le (by omega)]
      calc
        _ ≤ 3^(m-j)*5^(j-d)*5^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ pow)
        _ = _ := by rw [←eq];ring
    exact Nat.mul_le_mul_right _ c
  · simp [hi]

def shapeWordTail (r : ℕ) := badWordCount (8*r-1) (5*r)

theorem shapeWord_tilt (r : ℕ) (rp : 0<r) :
    84375^r*shapeWordTail r≤(8^8)^r := by
  have h:=badWord_tilt (m:=8*r-1) (d:=5*r) (by omega)
  have plus:=Nat.mul_le_mul_left 3 h
  have e : 8*r-1-5*r+1=3*r := by omega
  have fs : 3*(3^(8*r-1-5*r)*5^(5*r))=84375^r := by
    rw [show (84375:ℕ)=3^3*5^5 by decide,mul_pow,←pow_mul,←pow_mul,←e,pow_succ];ring
  have cap : 3*8^(8*r-1)≤(8^8)^r := by
    calc
      _ ≤ 8*8^(8*r-1) := Nat.mul_le_mul_right _ (by decide)
      _ = 8^(8*r) := by rw [Nat.mul_comm,←pow_succ];congr 1;omega
      _ = _ := pow_mul _ _ _
  change _*badWordCount (8*r-1) (5*r)≤_
  rw [←fs,Nat.mul_assoc];exact plus.trans cap

end CollatzLib.CycleShape
