import Init

/-!
The arithmetic of one induction step, cross-multiplied over naturals.
The children's denominators remain separate until the last cancellation.
-/
namespace Seat5Subspace

def costFactor (A : Nat) := 5 * A * A * ((2*A)^5 * (2*A)^5)

/-- Assemble the divisibility, magnitude, and rough-part estimates.
The letters c and t here stand for absolute values. -/
theorem cost_step {X Y Z gx gy gz rx ry rz px py pz D A c t n : Nat}
    (size : X*c*t ≤ n*A*Y*Z)
    (common : gy*gz*rz ≤ D*gx*c*t)
    (scaled : ry ≤ A*rx)
    (factors : py*pz ≤ D*px)
    (arity : n ≤ 5) (small : D ≤ (2*A)^5) :
    X*(gy*ry*py)*(gz*rz*pz) ≤ costFactor A*(gx*rx*px)*Y*Z := by
  calc
    _ = X * (gy*gz*rz) * ry * (py*pz) := by ac_rfl
    _ ≤ X * (D*gx*c*t) * (A*rx) * (D*px) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ common) scaled) factors
    _ = (X*c*t) * (D*D) * (gx*A*rx*px) := by ac_rfl
    _ ≤ (5*A*Y*Z) * ((2*A)^5*(2*A)^5) * (gx*A*rx*px) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.le_trans size (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ arity)))) (Nat.mul_le_mul small small))
    _ = _ := by unfold costFactor; ac_rfl

/-- Charging both shorter lists consumes one power of K. -/
theorem merge_cost {q K L F i j X Y Z U V W : Nat}
    (hp : 0 < X) (pv : 0 < V) (pw : 0 < W) (pf : 0 < F)
    (price : L*F ≤ K) (width : i+j ≤ q)
    (sy : Y ≤ F*X) (sz : Z ≤ F*X)
    (paid : X*V*W ≤ L*U*Y*Z)
    (left : Y^q ≤ (K^i*V)^q * Y^i)
    (right : Z^q ≤ (K^j*W)^q * Z^j) :
    X^q ≤ (K^(i+j+1)*U)^q * X^(i+j+1) := by
  have prod : Y^i * Z^j ≤ (F*X)^(i+j) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left sy _) (Nat.pow_le_pow_left sz _)
  have overhead : L^q * F^(i+j) ≤ K^q := by
    have h := Nat.pow_le_pow_left price q
    rw [Nat.mul_pow] at h
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pf width)) h
  have pos : 0 < V^q * W^q := Nat.mul_pos (Nat.pow_pos pv) (Nat.pow_pos pw)
  have grow := Nat.pow_le_pow_right hp (Nat.le_succ (i+j))
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    X^q * (V^q * W^q) = (X*V*W)^q := by rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_assoc]
    _ ≤ (L*U*Y*Z)^q := Nat.pow_le_pow_left paid _
    _ = (L*U)^q * (Y^q*Z^q) := by rw [Nat.mul_pow, Nat.mul_pow (L*U), Nat.mul_assoc]
    _ ≤ (L*U)^q * (((K^i*V)^q * Y^i) * ((K^j*W)^q * Z^j)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul left right)
    _ = ((L*U)^q * ((K^i*V)^q * (K^j*W)^q)) * (Y^i*Z^j) := by ac_rfl
    _ ≤ ((L*U)^q * ((K^i*V)^q * (K^j*W)^q)) * (F*X)^(i+j) :=
      Nat.mul_le_mul_left _ prod
    _ = (L^q*F^(i+j)) * ((K^(i+j)*U)^q*(V^q*W^q)) * X^(i+j) := by
      simp only [Nat.mul_pow, Nat.pow_add K]; ac_rfl
    _ ≤ K^q * ((K^(i+j)*U)^q*(V^q*W^q)) * X^(i+j+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ overhead) grow
    _ = _ := by rw [Nat.pow_succ K]; simp only [Nat.mul_pow]; ac_rfl


/-- At the dimension and coefficient limit the price is still at most K.
The proof compares exponents, never materializing the coefficients. -/
theorem price_limit {A B a : Nat} (bound : A ≤ 2^a) (hB : 14 + 13*a ≤ 6*B) :
    costFactor A * (2*A) ≤ 2^(6*B) := by
  have f : 2*A ≤ 2^(a+1) := by
    rw [Nat.pow_succ, Nat.mul_comm 2]
    exact Nat.mul_le_mul_right _ bound
  have g : (2*A)^5 ≤ 2^((a+1)*5) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left f _
  have h := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by decide : 5 ≤ 2^3) bound) bound)
      (Nat.mul_le_mul g g)) f
  have e : (3 + a + a + ((a+1)*5 + (a+1)*5)) + (a+1) ≤ 6*B := by omega
  have final := Nat.pow_le_pow_right (by decide : 0 < 2) e
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add, Nat.pow_add 2 ((a+1)*5)] at final
  exact Nat.le_trans h final

/-- A small projective height is already paid by the first factor of K. -/
theorem small_cost {q K n X U : Nat} (width : 2 ≤ n) (positive : 0 < X)
    (pk : 0 < K) (cheap : X ≤ K*U) :
    X^q ≤ (K^(n-1)*U)^q * X^(n-1) := by
  have h : K ≤ K^(n-1) := by
    simpa using Nat.pow_le_pow_right pk (show 1 ≤ n-1 by omega)
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans cheap (Nat.mul_le_mul_right _ h)) q)
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos positive))

/-- One large non-cancellation estimate needs only one power of X. -/
theorem easy_cost {q K n X U : Nat} (width : 2 ≤ n) (positive : 0 < X)
    (pk : 0 < K) (cheap : X^q ≤ U^q * X) :
    X^q ≤ (K^(n-1)*U)^q * X^(n-1) := by
  have h : X ≤ X^(n-1) := by
    simpa using Nat.pow_le_pow_right positive (show 1 ≤ n-1 by omega)
  exact Nat.le_trans cheap (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (Nat.pow_pos pk)) _) h)

end Seat5Subspace
#print axioms Seat5Subspace.cost_step
#print axioms Seat5Subspace.merge_cost
#print axioms Seat5Subspace.price_limit
#print axioms Seat5Subspace.small_cost
#print axioms Seat5Subspace.easy_cost
