import CollatzLib.OddProfile
namespace CollatzLib.CycleShape

theorem bad_tail_eq (m d : ℕ) : badWordCount m d=
    ∑j∈Finset.range (m+1-d),m.choose (d+j) := by
  unfold badWordCount chooseFold
  by_cases le:d≤m+1
  · have sp:=Finset.sum_range_add (fun j=>m.choose j*(if d<j+1 then 1 else 0)) d (m+1-d)
    rw [Nat.add_sub_of_le le] at sp;rw [sp]
    have low:(∑j∈Finset.range d,m.choose j*(if d<j+1 then 1 else 0))=0 := by
      apply Finset.sum_eq_zero;intro j hj
      have z:=Finset.mem_range.mp hj;simp [show ¬d<j+1 by omega]
    rw [low,zero_add];apply Finset.sum_congr rfl;intro j _
    simp [show d<d+j+1 by omega]
  · rw [Nat.sub_eq_zero_of_le (by omega),Finset.sum_range_zero]
    apply Finset.sum_eq_zero;intro j hj
    have z:=Finset.mem_range.mp hj;simp [show ¬d<j+1 by omega]

theorem bad_tail_split {m d : ℕ} (le : d≤m) :
    badWordCount m d=m.choose d+badWordCount m (d+1) := by
  rw [bad_tail_eq,bad_tail_eq,show m+1-d=(m+1-(d+1))+1 by omega,Finset.sum_range_succ']
  simp only [add_zero]
  rw [Nat.add_comm];congr 1
  apply Finset.sum_congr rfl;intro i _;congr 1;omega

private theorem ratio_sum {a b : ℕ} (ab:b≤a) (f : ℕ→ℕ) (N : ℕ)
    (rec : ∀i<N,a*f (i+1)≤b*f i) :
    (a-b)*(∑i∈Finset.range (N+1),f i)≤a*f 0 := by
  have sum:=Finset.sum_le_sum (s:=Finset.range N) (fun i hi=>rec i (Finset.mem_range.mp hi))
  rw [←Finset.mul_sum,←Finset.mul_sum] at sum
  let tot:=∑i∈Finset.range (N+1),f i
  have s1:tot=(∑i∈Finset.range N,f (i+1))+f 0:=Finset.sum_range_succ' f N
  have s2:tot=(∑i∈Finset.range N,f i)+f N:=Finset.sum_range_succ f N
  change (a-b)*tot≤a*f 0
  have v:=(Nat.mul_le_mul_left b (show ∑i∈Finset.range N,f i≤tot by omega))
  rw [Nat.sub_mul]
  apply Nat.sub_le_of_le_add
  nlinarith only [sum,v,congrArg (fun z=>a*z) s1]

/-- A rigorous geometric tail correction for exact binomial weights.
No floating point, asymptotic estimate, or probabilistic premise. -/
theorem bad_tail_geom {m d : ℕ} (le : d≤m) (pos : m-d<d+1) :
    badWordCount m d≤(d+1)*m.choose d/(d+1-(m-d)) := by
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt pos)).mpr
  rw [Nat.mul_comm,bad_tail_eq,show m+1-d=(m-d)+1 by omega]
  apply ratio_sum pos.le (fun i=>m.choose (d+i)) (m-d)
  intro i _
  calc
    (d+1)*m.choose (d+(i+1)) ≤ (d+i+1)*m.choose (d+(i+1)) := Nat.mul_le_mul_right _ (by omega)
    _ = (m-(d+i))*m.choose (d+i) := by
      rw [←Nat.add_assoc,Nat.mul_comm (d+i+1),Nat.choose_succ_right_eq,Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

def tailEstimate (m : ℕ) : ℕ→ℕ→ℕ→ℕ
  | 0,d,c => if m<d then 0 else if m-d<d+1 then (d+1)*c/(d+1-(m-d)) else 2^m
  | s+1,d,c => if m<d then 0 else c+tailEstimate m s (d+1) (c*(m-d)/(d+1))

theorem tailEstimate_upper (m s d : ℕ) : badWordCount m d≤tailEstimate m s d (m.choose d) := by
  induction s generalizing d with
  | zero =>
    rw [tailEstimate]
    by_cases large:m<d
    · rw [if_pos large,bad_tail_eq,Nat.sub_eq_zero_of_le (by omega)];simp
    · rw [if_neg large];split
      · exact bad_tail_geom (by omega) (by assumption)
      · have b:=oddMass_formula m (fun _=>1)
        unfold badWordCount chooseFold;rw [←Nat.sum_range_choose]
        apply Finset.sum_le_sum;intro i _;by_cases h : d < i + 1 <;> simp [h]
  | succ s ih =>
    rw [tailEstimate];split
    · rw [bad_tail_eq,Nat.sub_eq_zero_of_le (by omega)];simp
    · rename_i small
      rw [bad_tail_split (by omega : d≤m),←Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by omega)]
      exact Nat.add_le_add_left (ih (d+1)) _
end CollatzLib.CycleShape
