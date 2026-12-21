import CollatzLib.FiniteModulusBarrier

namespace CollatzLib.CycleShape
open Collatz

/-- Every odd step has at least one following half in this linear word. -/
inductive Separated : List Bool → Prop
  | nil : Separated []
  | half {t} : Separated t → Separated (false::t)
  | oddHalf {t} : Separated t → Separated (true::false::t)

theorem Separated.append {r t : List Bool} (h : Separated r) (ht : Separated t) : Separated (r++t) := by
  induction h with
  | nil => exact ht
  | half h ih => exact .half ih
  | oddHalf h ih => exact .oddHalf ih

theorem Separated.tail {b : Bool} {t : List Bool} (h : Separated (b::t)) : Separated t := by
  cases h with
  | half h => exact h
  | oddHalf h => exact .half h

theorem separated_schedule {J : ℕ→ℕ} {a : ℕ} (inc : ∀i<a, J i<J (i+1)) :
    Separated (scheduleWord J a) := by
  have hz (d : ℕ) : Separated (List.replicate d false) := by
    induction d with
    | zero => exact .nil
    | succ d ih => rw [List.replicate_succ]; exact .half ih
  induction a with
  | zero => exact .nil
  | succ a ih =>
    apply Separated.append (ih (fun i hi => inc i (by omega)))
    have hj := inc a (by omega)
    obtain ⟨d,hd⟩ : ∃d,J (a+1)-J a=d+1 := ⟨J (a+1)-J a-1,by omega⟩
    rw [oddRun,hd,List.replicate_succ];exact .oddHalf (hz d)

def qStep (q y : ℕ) := if y%2=0 then y/2 else 3*y+q
def qIter (q : ℕ) : ℕ → ℕ → ℕ
  | 0,y => y
  | k+1,y => qIter q k (qStep q y)
def qTrace (q : ℕ) : ℕ → ℕ → List Bool
  | 0,_ => []
  | k+1,y => (if y%2=0 then false else true) :: qTrace q k (qStep q y)

theorem rotated_counts (b : Bool) (t : List Bool) :
    oddSteps (t++[b])=oddSteps (b::t) ∧ halves (t++[b])=halves (b::t) := by
  cases b <;> simp [odd_append,halves_append,oddSteps,halves]

theorem separated_follow (r p : List Bool) (h : Separated r) (q : ℕ)
    (hg : 3^oddSteps (r++p) ≤ 2^halves (r++p))
    (hq : q=2^halves (r++p)-3^oddSteps (r++p)) :
    qTrace q r.length (offset (r++p))=r ∧ qIter q r.length (offset (r++p))=offset (p++r) := by
  induction r generalizing p with
  | nil => simp [qIter,qTrace]
  | cons b r ih =>
    let t:=r++p
    have hp : (if offset (b::t)%2=0 then false else true)=b := by
      cases b with
      | false => simp
      | true =>
        cases h with
        | @oddHalf tt h =>
          dsimp [t]; simp only [List.cons_append,offset_odd,offset_even]
          have hodd (i : ℕ) : 3^i%2=1 := by
            induction i with
            | zero => decide
            | succ i ih => rw [pow_succ,Nat.mul_mod,ih]
          have hval := hodd (oddSteps (false::(tt++p)))
          split <;> first | rfl | omega
    have hs : qStep q (offset (b::t)) = offset (t++[b]) := by
      cases b with
      | false => simp [qStep,rotate_even_offset]
      | true =>
        have h3 : 3^oddSteps (true::t) ≤ 2^halves t := hg
        have hd : q=2^halves t-3^oddSteps (true::t) := hq
        have hne : offset (true::t)%2≠0 := by intro hh;simp only [hh,if_pos rfl] at hp; contradiction
        rw [qStep,if_neg hne,rotate_odd_offset _ h3,hd]
    obtain ⟨ha,hb⟩ := rotated_counts b t
    have h1 : 3^oddSteps (r++(p++[b])) ≤ 2^halves (r++(p++[b])) := by
      rw [←List.append_assoc]; change 3^oddSteps (t++[b]) ≤ 2^halves (t++[b]); rwa [ha,hb]
    have h2 : q=2^halves (r++(p++[b]))-3^oddSteps (r++(p++[b])) := by
      rw [←List.append_assoc];change q=2^halves (t++[b])-3^oddSteps (t++[b]);rwa [ha,hb]
    obtain ⟨ht,hv⟩ := ih (p++[b]) h.tail h1 h2
    change ((if offset (b::t)%2=0 then false else true)::qTrace q r.length (qStep q (offset (b::t))))=b::r ∧
      qIter q r.length (qStep q (offset (b::t)))=offset (p++b::r)
    rw [hp,hs]
    dsimp only [t]; rw [List.append_assoc,ht,hv,List.append_assoc];exact ⟨rfl,rfl⟩

theorem rational_word_realization (w : List Bool) (h : Separated w)
    (hg : 3^oddSteps w≤2^halves w) :
    let d:=2^halves w-3^oddSteps w
    qTrace d w.length (offset w)=w ∧ qIter d w.length (offset w)=offset w := by
  simpa using separated_follow w [] h (2^halves w-3^oddSteps w) (by simpa) (by simp)

theorem lift_trace {q M : ℕ} (hq : q%2=1) (k n y : ℕ)
    (h : q*n ≡ y [MOD M*2^k]) :
    trace k n=qTrace q k y ∧ q*iterate k n ≡ qIter q k y [MOD M] := by
  induction k generalizing n y with
  | zero => simpa [trace,qTrace,iterate,qIter] using h
  | succ k ih =>
    let K:=M*2^k
    have hh : q*n ≡ y [MOD 2*K] := by simpa [K,pow_succ,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using h
    have ep := Nat.ModEq.of_dvd (dvd_mul_right 2 K) hh
    change (q*n)%2=y%2 at ep
    rw [Nat.mul_mod,hq,one_mul,Nat.mod_mod] at ep
    have hs : q*(step n) ≡ qStep q y [MOD K] := by
      by_cases he : n%2=0
      · have hy : y%2=0 := by omega
        apply Nat.ModEq.mul_left_cancel' (c := 2) (by decide)
        rw [step,qStep,if_pos he,if_pos hy]
        have hen : 2*(n/2)=n := by omega
        have hey : 2*(y/2)=y := by omega
        rwa [hey,show 2*(q*(n/2))=q*(2*(n/2)) by ring,hen]
      · have hy : y%2≠0 := by omega
        rw [step,qStep,if_neg he,if_neg hy]
        have hx := ((Nat.ModEq.of_dvd (dvd_mul_left K 2) hh).mul_left 3).add_right q
        convert hx using 1 <;> ring
    have ⟨ht,hr⟩ := ih (step n) (qStep q y) hs
    simp only [trace,qTrace,iterate,qIter,ht,ep,true_and,List.cons.injEq,eq_self]
    exact hr

theorem large_inverse_lift {q K : ℕ} (hco : Nat.Coprime q K) (hk : 1<K) (C R : ℕ) :
    ∃ n, R<n ∧ q*n ≡ C [MOD K] := by
  obtain ⟨z,_,hz⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco hk
  have hz' : q*z ≡ 1 [MOD K] := by simpa [Nat.ModEq,Nat.mod_eq_of_lt hk] using hz
  let n:=z*C+K*(R+1)
  have hn : n ≡ z*C [MOD K] := by unfold Nat.ModEq;dsimp only [n];simp
  have hg : R+1≤K*(R+1) := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨n,by dsimp only [n];omega,?_⟩
  have h0 := hn.mul_left q
  have h1 := hz'.mul_right C
  simpa [Nat.mul_assoc] using h0.trans (by simpa [Nat.mul_assoc] using h1)

theorem shadow_of_word {M R : ℕ} (hm : 0<M) (w : List Bool) (hsep : Separated w)
    (ha : 0<oddSteps w) (hg : 3^oddSteps w<2^halves w)
    (hco : Nat.Coprime (2^halves w-3^oddSteps w) M) :
    ∃ n, R<n ∧ trace w.length n=w ∧ iterate w.length n ≡ n [MOD M] ∧ iterate w.length n<n := by
  let V:=2^halves w
  let U:=3^oddSteps w
  let q:=V-U
  let K:=M*2^w.length
  have hb : 0<halves w := by
    by_contra! h0;have hz : halves w=0 := by omega
    rw [hz,pow_zero] at hg;exact (not_lt_of_ge (Nat.one_le_pow _ _ (by decide))) hg
  have hl : 0<w.length := by by_contra! h;have hw : w=[] := List.length_eq_zero_iff.mp (by omega);rw [hw] at ha;contradiction
  have hq : 0<q := Nat.sub_pos_of_lt hg
  have hcop : q.Coprime 2 := (gap_coprime ha hb hg).1
  have qodd : q%2=1 := by have h := Nat.prime_two.coprime_iff_not_dvd.mp hcop.symm;omega
  have hk : 1<K := lt_of_lt_of_le (Nat.one_lt_pow hl.ne' (by decide : 1<2)) (Nat.le_mul_of_pos_left _ hm)
  have hck : q.Coprime K := hco.mul_right (hcop.pow_right _)
  obtain ⟨n,hn,hs⟩ := large_inverse_lift hck hk (offset w) (R+offset w)
  obtain ⟨ht,hend⟩ := lift_trace (M := M) qodd w.length n (offset w) hs
  obtain ⟨hqt,hqi⟩ := rational_word_realization w hsep hg.le
  change qTrace q w.length (offset w)=w at hqt
  change qIter q w.length (offset w)=offset w at hqi
  rw [hqt] at ht;rw [hqi] at hend
  refine ⟨n,by omega,ht,?_,?_⟩
  · apply Nat.ModEq.cancel_left_of_coprime hco.symm.gcd_eq_one
    exact hend.trans (Nat.ModEq.of_dvd (dvd_mul_right M (2^w.length)) hs).symm
  · have h := affine w.length n
    rw [ht] at h
    change V*iterate w.length n=U*n+offset w at h
    have hcn : n≤q*n := Nat.le_mul_of_pos_left _ hq
    have hv : V=U+q := by dsimp only [q];change U<V at hg;omega
    by_contra! hi
    have hh := Nat.mul_le_mul_left V hi
    have he : V*n=U*n+q*n := by rw [hv];ring
    rw [he,h] at hh
    omega

/-- No fixed modulus, fixed minimum, and finite observation length can
uniformly distinguish integer closure by word compatibility, size, and
modular closure alone. The witness is an honest, strictly descending
finite trajectory, not an integer countercycle. -/
theorem unbounded_modular_false_returns (M R : ℕ) (hm : 0<M) :
    ∃ w : List Bool, R<oddSteps w ∧
      let d:=2^halves w-3^oddSteps w
      d.Coprime M ∧ ¬d∣offset w ∧ R*d<offset w ∧
      ∀ N, ∃ n, N<n ∧ trace w.length n=w ∧ iterate w.length n≡n [MOD M] ∧ iterate w.length n<n := by
  obtain ⟨a,b,J,ha,h0,hb,hstrict,hg,hodd,hhalf,hcop,hbad,hmin,_⟩ := unbounded_blind_words M R hm
  let w:=scheduleWord J a
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · rw [show oddSteps w=a from hodd];exact ha
  · change Nat.Coprime (2^halves w-3^oddSteps w) M; rw [show halves w=b from hhalf,show oddSteps w=a from hodd];exact hcop
  · change ¬(2^halves w-3^oddSteps w) ∣ offset w; rw [show halves w=b from hhalf,show oddSteps w=a from hodd];exact hbad
  · change R*(2^halves w-3^oddSteps w)<offset w; rw [show halves w=b from hhalf,show oddSteps w=a from hodd];exact hmin
  · intro N
    apply shadow_of_word hm w (separated_schedule hstrict)
    · change 0<oddSteps (scheduleWord J a);rw [hodd];omega
    · change 3^oddSteps (scheduleWord J a)<2^halves (scheduleWord J a);rwa [hodd,hhalf]
    · change Nat.Coprime (2^halves (scheduleWord J a)-3^oddSteps (scheduleWord J a)) M;rwa [hodd,hhalf]
end CollatzLib.CycleShape
