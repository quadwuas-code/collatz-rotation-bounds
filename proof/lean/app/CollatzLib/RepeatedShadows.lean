import CollatzLib.NonintegralWordLifting

namespace CollatzLib.CycleShape
open Collatz

theorem numerator_q (q k y : ℕ) :
    2^halves (qTrace q k y)*qIter q k y = 3^oddSteps (qTrace q k y)*y+q*offset (qTrace q k y) := by
  induction k generalizing y with
  | zero => simp [qTrace,qIter,oddSteps,halves]
  | succ k ih =>
    have hh := ih (qStep q y)
    by_cases h:y%2=0
    · simp only [qTrace,h,ite_true,qIter,halves,oddSteps,offset_even,pow_succ]
      have he : 2*qStep q y=y := by simp only [qStep,h,ite_true];omega
      calc
        _ = 2*(2^halves (qTrace q k (qStep q y))*qIter q k (qStep q y)) := by ring
        _ = 3^oddSteps (qTrace q k (qStep q y))*(2*qStep q y)+q*(2*offset (qTrace q k (qStep q y))) := by rw [hh];ring
        _ = _ := by rw [he]
    · simp only [qTrace,h,ite_false,qIter,halves,oddSteps,offset_odd,pow_succ]
      rw [hh]
      have he : qStep q y=3*y+q := by simp [qStep,h]
      rw [show 3^oddSteps (qTrace q k (qStep q y))*qStep q y =
        3^oddSteps (qTrace q k (qStep q y))*(3*y+q) from congrArg _ he];ring

theorem q_add (q i j y : ℕ) :
    qTrace q (i+j) y = qTrace q i y ++ qTrace q j (qIter q i y) ∧
    qIter q (i+j) y = qIter q j (qIter q i y) := by
  induction i generalizing y with
  | zero => simp [qTrace,qIter]
  | succ i ih => rw [Nat.succ_add];simp [qTrace,qIter,(ih (qStep q y)).1,(ih (qStep q y)).2]

theorem q_period_repeats {q y k : ℕ} (hper : qIter q k y=y) (r : ℕ) :
    qTrace q (r*k) y=(List.replicate r (qTrace q k y)).flatten ∧ qIter q (r*k) y=y := by
  induction r with
  | zero => simp [qTrace,qIter]
  | succ r ih =>
    rw [Nat.succ_mul,Nat.add_comm (r*k) k,(q_add q k (r*k) y).1,(q_add q k (r*k) y).2,hper,ih.1,ih.2,List.replicate_succ]
    exact ⟨rfl,rfl⟩

theorem repeated_counts (w : List Bool) (r : ℕ) :
    oddSteps (List.replicate r w).flatten = r*oddSteps w ∧
    halves (List.replicate r w).flatten = r*halves w := by
  induction r with
  | zero => simp [oddSteps,halves]
  | succ r ih => simp [List.replicate_succ,odd_append,halves_append,ih,Nat.succ_mul,Nat.add_comm]

/-- Any positive rational generalized cycle (numerator y, odd denominator q)
can be shadowed for any specified number of full turns on honest positive
integer starts, modulo any modulus coprime to q. -/
theorem repeated_shadow {M q y k : ℕ} (hm : 0<M) (hq : 0<q) (hodd : q%2=1)
    (hco : q.Coprime M) (hk : 0<k) (hc : qIter q k y=y)
    (hg : 3^oddSteps (qTrace q k y)<2^halves (qTrace q k y))
    {r : ℕ} (hr : 0<r) (N : ℕ) :
    ∃ n, N<n ∧ trace (r*k) n=(List.replicate r (qTrace q k y)).flatten ∧
      (∀ j≤r, iterate (j*k) n ≡ n [MOD M]) ∧ iterate (r*k) n < n := by
  let K:=M*2^(r*k)
  have hK : 1<K := lt_of_lt_of_le (Nat.one_lt_pow (Nat.mul_pos hr hk).ne' (by decide : 1<2)) (Nat.le_mul_of_pos_left _ hm)
  have hc2 : q.Coprime 2 := Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega))
  obtain ⟨n,hn,hs⟩ := large_inverse_lift (K := K) (hco.mul_right (hc2.pow_right _)) hK y (N+y)
  obtain ⟨ht,he⟩ := lift_trace (M := M) hodd (r*k) n y hs
  obtain ⟨htr,hy⟩ := q_period_repeats hc r
  rw [hy] at he
  refine ⟨n,by omega,ht.trans htr,?_,?_⟩
  · intro j hj
    have hd : M*2^(j*k) ∣ K := Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (Nat.mul_le_mul_right k hj))
    have hjv := (lift_trace (M := M) hodd (j*k) n y (Nat.ModEq.of_dvd hd hs)).2
    rw [(q_period_repeats hc j).2] at hjv
    exact Nat.ModEq.cancel_left_of_coprime hco.symm.gcd_eq_one (hjv.trans (Nat.ModEq.of_dvd (dvd_mul_right M _) hs).symm)
  let W:=qTrace q (r*k) y
  let U:=3^oddSteps W
  let V:=2^halves W
  have hbig : U<V := by
    dsimp [U,V,W]; rw [htr,(repeated_counts _ r).1,(repeated_counts _ r).2,Nat.mul_comm r,Nat.mul_comm r,pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left hg hr.ne'
  have aff := affine (r*k) n
  rw [ht] at aff
  change V*iterate (r*k) n = U*n+offset W at aff
  have aq := numerator_q q (r*k) y
  rw [hy] at aq
  change V*y=U*y+q*offset W at aq
  have hnq : y<q*n := lt_of_lt_of_le (by omega : y<n) (Nat.le_mul_of_pos_left _ hq)
  by_contra! hle
  have h1 := Nat.mul_le_mul_left (q*V) hle
  have h2 : (V-U)*y < (V-U)*(q*n) := Nat.mul_lt_mul_of_pos_left hnq (Nat.sub_pos_of_lt hbig)
  rw [Nat.sub_mul,Nat.sub_mul] at h2
  have h3 := Nat.mul_le_mul_right y hbig.le
  have h4 := Nat.mul_le_mul_right (q*n) hbig.le
  have h5 : q*V*iterate (r*k) n = q*(U*n)+q*offset W := by rw [Nat.mul_assoc,aff];ring
  have h6 : q*V*n=V*(q*n) := by ring
  have h7 : q*(U*n)=U*(q*n) := by ring
  rw [h5,h6,h7] at h1
  omega

theorem arbitrary_modulus_repeated_shadows (M R : ℕ) (hm : 0<M) :
    ∃ w : List Bool, R<oddSteps w ∧
      let d:=2^halves w-3^oddSteps w
      d.Coprime M ∧ ¬d∣offset w ∧ R*d<offset w ∧
      ∀ r, 0<r → ∀ N, ∃ n, N<n ∧ trace (r*w.length) n=(List.replicate r w).flatten ∧
        (∀ j≤r, iterate (j*w.length) n≡n [MOD M]) ∧ iterate (r*w.length) n<n := by
  obtain ⟨a,b,J,ha,_,_,hstrict,hg,hodd,hhalf,hcop,hbad,hmin,_⟩ := unbounded_blind_words M R hm
  let w:=scheduleWord J a
  let d:=2^b-3^a
  have ha' : oddSteps w=a := hodd
  have hb' : halves w=b := hhalf
  have hg' : 3^oddSteps w<2^halves w := by rwa [ha',hb']
  have hd : 0<d := Nat.sub_pos_of_lt hg
  have haa : 0<a := by omega
  have hbb : 0<b := by
    by_contra! h
    have he : b=0 := by omega
    rw [he,pow_zero] at hg
    exact (not_lt_of_ge (Nat.one_le_pow _ _ (by decide))) hg
  have hc2 := (gap_coprime haa hbb hg).1
  have hdodd : d%2=1 := by have hh := Nat.prime_two.coprime_iff_not_dvd.mp hc2.symm;change ¬2∣d at hh;omega
  have hl : 0<w.length := by by_contra! h;have hw : w=[] := List.length_eq_zero_iff.mp (by omega);rw [hw] at ha';simp [oddSteps] at ha';omega
  obtain ⟨hqt,hqp⟩ := rational_word_realization w (separated_schedule hstrict) hg'.le
  rw [ha',hb'] at hqt hqp
  change qTrace d w.length (offset w)=w at hqt
  change qIter d w.length (offset w)=offset w at hqp
  refine ⟨w,by rwa [ha'],?_,?_,?_,?_⟩
  · rwa [ha',hb']
  · rwa [ha',hb']
  · rwa [ha',hb']
  · intro r hr N
    have hgreal : 3^oddSteps (qTrace d w.length (offset w))<2^halves (qTrace d w.length (offset w)) := by rwa [hqt]
    simpa only [hqt] using repeated_shadow hm hd hdodd hcop hl hqp hgreal hr N
end CollatzLib.CycleShape
