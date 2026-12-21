import CollatzLib.InvariantShell
namespace CollatzLib.CycleShape

noncomputable def bandMass (S : Finset ℕ) (x y : ℕ) : ℝ :=
  ∑n∈S,if x≤n ∧ n<y then (1:ℝ)/n else 0

theorem band_split (S : Finset ℕ) {x y z : ℕ} (xy:x≤y) (yz:y≤z) :
    bandMass S x z=bandMass S x y+bandMass S y z := by
  unfold bandMass;rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl
  intro n _
  by_cases a : n < x
  · simp [show ¬x≤n by omega,show ¬y≤n by omega]
  by_cases b : n < y
  · simp [show x≤n by omega,b,show n<z by omega,show ¬y≤n by omega]
  by_cases c : n < z
  · simp [show x≤n by omega,show y≤n by omega,c,b]
  · simp [b,c]

@[simp] private theorem band_self (S : Finset ℕ) (x : ℕ) : bandMass S x x=0 := by
  unfold bandMass
  apply Finset.sum_eq_zero;intro n _
  simp [show ¬(x≤n ∧ n<x) by omega]

private theorem band_dyad (S : Finset ℕ) (ns:∀n∈S,NewOdd n) (cl:HopClosed S)
    (r j : ℕ) (large:27≤r) :
    bandMass S (2^(8*r+j)) (2^(8*r+j+1))≤2*shellRate^r := by
  let Y:=2^(8*r+j)
  let B:=S.filter (fun n=>Y≤n ∧ n<2^(8*r+j+1))
  have y0:0<Y:=Nat.two_pow_pos _
  have cnt:=invariant_shell_count S ns cl r j large
  change B.card≤2^(j+1)*shapeWordTail r at cnt
  have tilt:=shapeWord_tilt r (by omega)
  have prod:84375^r*B.card≤2^(j+1)*(8^8)^r := by
    have a:=Nat.mul_le_mul_left (84375^r) cnt
    have b:=Nat.mul_le_mul_left (2^(j+1)) tilt
    nlinarith only [a,b]
  have c:(84375:ℝ)^r*(B.card:ℝ)≤(2:ℝ)^(j+1)*(8^8:ℝ)^r := by exact_mod_cast prod
  have id : (84375:ℝ)^r*(2*shellRate^r*(2:ℝ)^(8*r+j))=2^(j+1)*(8^8:ℝ)^r := by
    have base:(84375:ℝ)*shellRate*2^8=8^8 := by norm_num [shellRate]
    rw [←base,pow_add,pow_mul,pow_succ 2 j,mul_pow,mul_pow];ring
  calc
    _ = ∑n∈B,(1:ℝ)/n := by dsimp only [B,Y];unfold bandMass;rw [Finset.sum_filter]
    _ ≤ ∑_∈B,(1:ℝ)/Y := by
      apply Finset.sum_le_sum;intro n hn
      exact one_div_le_one_div_of_le (by exact_mod_cast y0) (by exact_mod_cast (Finset.mem_filter.mp hn).2.1)
    _ = (B.card:ℝ)/(Y:ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      apply (div_le_iff₀ (by exact_mod_cast y0)).mpr
      apply (mul_le_mul_iff_right₀ (by positivity : 0<(84375:ℝ)^r)).mp
      dsimp [Y];push_cast;rw [id];exact c

private theorem band_octave (S : Finset ℕ) (ns:∀n∈S,NewOdd n) (cl:HopClosed S)
    (r j : ℕ) (large:27≤r) :
    bandMass S (2^(8*r)) (2^(8*r+j))≤(j:ℝ)*(2*shellRate^r) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [←Nat.add_assoc,band_split S
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right (8*r) j))
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ _))]
    have t:=band_dyad S ns cl r j large;push_cast;linarith

private theorem band_stack (S : Finset ℕ) (ns:∀n∈S,NewOdd n) (cl:HopClosed S)
    (R t : ℕ) (large:27≤R) :
    bandMass S (2^(8*R)) (2^(8*(R+t))) ≤
      72*(shellRate^R-shellRate^(R+t)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have level : 8*(R+(t+1))=8*(R+t)+8 := by omega
    rw [level,band_split S
      (Nat.pow_le_pow_right (by decide : 0<2) (show 8*R≤8*(R+t) by omega))
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right _ 8))]
    have next:=band_octave S ns cl (R+t) 8 (by omega)
    have p : 0≤shellRate^(R+t):=by unfold shellRate;positivity
    rw [←Nat.add_assoc R t 1,pow_succ shellRate (R+t)];dsimp only [shellRate] at *;push_cast at next
    linarith only [ih,next,p]

/-- The high tail costs only 72 (65536/84375)^R, via injection into
the same invariant family and the exact tilted odd parity moment. -/
theorem newOdd_high_tail (R : ℕ) (large:27≤R) (S : Finset ℕ)
    (lo:∀n∈S,2^(8*R)≤n) (ns:∀n∈S,NewOdd n) :
    ∑n∈S,(1:ℝ)/n≤72*shellRate^R := by
  classical
  obtain ⟨T,sub,cl,newT⟩:=newOdd_closed_cover S ns
  let t:=S.sup id
  have hi (n:ℕ) (hn:n∈S) : n<2^(8*(R+t)) := by
    have b:n≤t:=Finset.le_sup (f:=id) hn
    exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  let f (n:ℕ):ℝ:=if 2^(8*R)≤n ∧ n<2^(8*(R+t)) then 1/n else 0
  have eq : (∑n∈S,(1:ℝ)/n)=∑n∈S,f n := Finset.sum_congr rfl (by intro n hn;simp [f,lo n hn,hi n hn])
  have lk: (∑n∈S,f n)≤∑n∈T,f n:=Finset.sum_le_sum_of_subset_of_nonneg sub (by intro n _ _;dsimp [f];split <;> positivity)
  have ub:=band_stack T newT cl R t large
  change (∑n∈T,f n)≤_ at ub
  have p:0≤shellRate^(R+t):=by unfold shellRate;positivity
  linarith
end CollatzLib.CycleShape
