import CollatzLib.OddProfile
namespace CollatzLib.CycleShape

private theorem three_groups (x M : ℕ) (unit : M%3≠0) :
    (if x%3≠0 then 1 else 0)+(if (x+M)%3≠0 then 1 else 0)+
      (if (x+2*M)%3≠0 then 1 else 0)=2 := by
  have m : M%3=1 ∨ M%3=2 := by omega
  have z : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rw [Nat.add_mod x M,Nat.add_mod x (2*M),Nat.mul_mod 2 M]
  rcases m with a|a <;> rcases z with b|b|b <;> simp [a,b]

private theorem unit_progression_bound (Q r M : ℕ) (unit : M%3≠0) :
    ((Finset.range Q).filter (fun q=>(r+M*q)%3≠0)).card≤Q-Q/3 := by
  rw [Finset.card_filter]
  induction Q using Nat.strong_induction_on with
  | ind Q ih =>
    by_cases small:Q<3
    · rw [Nat.div_eq_of_lt small,Nat.sub_zero]
      calc
        _ ≤ ∑_∈Finset.range Q,1 := Finset.sum_le_sum (by intro q _;split <;> omega)
        _ = _ := by simp
    · let q:=Q-3
      have v : q<Q:=by dsimp [q];omega
      have u:=ih q v
      have eq:Q=q+3:=by dsimp [q];omega
      rw [eq,Finset.sum_range_add]
      have term : (∑i∈Finset.range 3, if (r+M*(q+i))%3≠0 then 1 else 0)=2 := by
        simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero,Nat.add_mul,Nat.mul_add,
          Nat.mul_one,Nat.mul_zero]
        have e:=three_groups (r+M*q) M unit
        convert e using 1 <;> ring_nf
      rw [term];omega

private theorem two_pow_nonthree (t : ℕ) : (2^t)%3≠0 := by
  have z : (2^t)%3=1 ∨ (2^t)%3=2 := by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ,Nat.mul_mod];rcases ih with h|h <;> simp [h]
  omega

/-- Every bad binary residue has at most Q-floor(Q/3) potentially
cyclic lifts in a box of Q whole periods, since positive cycle members
cannot be divisible by three. No independence approximation. -/
theorem binary_bad_count (t d Q : ℕ) (S : Finset ℕ)
    (box : ∀n∈S,n<2^(t+1)*Q)
    (hyp : ∀n∈S,n%2=1 ∧ n%3≠0 ∧ d<shortCount (t+1) n) :
    S.card≤(Q-Q/3)*badWordCount t d := by
  classical
  let M:=2^(t+1)
  have mp:0<M:=Nat.two_pow_pos _
  have m2:M%2=0:=by dsimp [M];rw [pow_succ];simp
  let W:=(Finset.range M).filter (fun n=>n%2=1 ∧ d<shortCount (t+1) n)
  have project (n : ℕ) (hn:n∈S) : n%M∈W := by
    obtain ⟨b,_,a⟩:=hyp n hn
    have eq:=Nat.mod_add_div n M
    have co:=(short_shift (t+1) (n%M) (n/M)).1
    change shortCount (t+1) (n%M+M*(n/M))=shortCount (t+1) (n%M) at co
    have hco:shortCount (t+1) n=shortCount (t+1) (n%M):=by rw [eq] at co;exact co
    have even: (M*(n/M))%2=0 := by rw [Nat.mul_mod,m2,zero_mul,Nat.zero_mod]
    have par:=congrArg (fun z=>z%2) eq
    change (n%M+M*(n/M))%2=n%2 at par
    rw [Nat.add_mod,even,add_zero,Nat.mod_mod,b] at par
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ mp),par,by rwa [←hco]⟩
  have fiber (r : ℕ) (hr:r∈W) : (S.filter (fun n=>n%M=r)).card≤Q-Q/3 := by
    let F:=S.filter (fun n=>n%M=r)
    let U:=(Finset.range Q).filter (fun q=>(r+M*q)%3≠0)
    have maps : Set.MapsTo (fun n=>n/M) (F:Set ℕ) (U:Set ℕ) := by
      intro n hn
      obtain ⟨ns,rem⟩:=Finset.mem_filter.mp hn
      have bound:=box n ns
      have eq:=Nat.mod_add_div n M;rw [rem] at eq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using bound)),
        by rw [eq];exact (hyp n ns).2.1⟩
    have inj : Set.InjOn (fun n=>n/M) (F:Set ℕ) := by
      intro n hn m hm div
      change n/M=m/M at div
      have a:=Nat.mod_add_div n M;have b:=Nat.mod_add_div m M
      rw [(Finset.mem_filter.mp hn).2,div] at a;rw [(Finset.mem_filter.mp hm).2] at b;omega
    exact (Finset.card_le_card_of_injOn _ maps inj).trans (unit_progression_bound Q r M (two_pow_nonthree _))
  calc
    _ = ∑r∈W,(S.filter (fun n=>n%M=r)).card := Finset.card_eq_sum_card_fiberwise project
    _ ≤ ∑_∈W,(Q-Q/3) := Finset.sum_le_sum fiber
    _ = _ := by simp [W,M,badWord_card,Nat.mul_comm]
theorem binary_window_count (t d Q K : ℕ) (S : Finset ℕ)
    (box : ∀n∈S,K≤n ∧ n<K+2^(t+1)*Q)
    (hyp : ∀n∈S,n%2=1 ∧ n%3≠0 ∧ d<shortCount (t+1) n) :
    S.card≤(Q-Q/3)*badWordCount t d := by
  classical
  let M:=2^(t+1)
  have mp:0<M:=Nat.two_pow_pos _
  have m2:M%2=0:=by dsimp [M];rw [pow_succ];simp
  let W:=(Finset.range M).filter (fun n=>n%2=1 ∧ d<shortCount (t+1) n)
  have project (n : ℕ) (hn:n∈S) : n%M∈W := by
    obtain ⟨b,_,a⟩:=hyp n hn
    have eq:=Nat.mod_add_div n M
    have co:=(short_shift (t+1) (n%M) (n/M)).1
    change shortCount (t+1) (n%M+M*(n/M))=shortCount (t+1) (n%M) at co
    have hco:shortCount (t+1) n=shortCount (t+1) (n%M):=by rw [eq] at co;exact co
    have even: (M*(n/M))%2=0 := by rw [Nat.mul_mod,m2,zero_mul,Nat.zero_mod]
    have par:=congrArg (fun z=>z%2) eq
    change (n%M+M*(n/M))%2=n%2 at par
    rw [Nat.add_mod,even,add_zero,Nat.mod_mod,b] at par
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ mp),par,by rwa [←hco]⟩
  have fiber (r : ℕ) (hr:r∈W) : (S.filter (fun n=>n%M=r)).card≤Q-Q/3 := by
    let F:=S.filter (fun n=>n%M=r)
    by_cases non:F.Nonempty
    · let z:=F.min' non
      have hz:z∈F:=Finset.min'_mem _ non
      let delta:=fun n:ℕ=>n/M-z/M
      let V:=(Finset.range Q).filter (fun q=>(z+M*q)%3≠0)
      have repr (n:ℕ) (hn:n∈F) : z+M*delta n=n := by
        have zn:=Finset.min'_le _ n hn
        have div:z/M≤n/M:=Nat.div_le_div_right zn
        have a:=Nat.mod_add_div n M;have b:=Nat.mod_add_div z M
        rw [(Finset.mem_filter.mp hn).2] at a;rw [(Finset.mem_filter.mp hz).2] at b
        dsimp [delta]
        have eq:=Nat.mul_le_mul_left M div
        rw [Nat.mul_sub_left_distrib]
        omega
      have maps : Set.MapsTo delta (F:Set ℕ) (V:Set ℕ) := by
        intro n hn
        have a:=(box n (Finset.mem_filter.mp hn).1).2
        have b:=(box z (Finset.mem_filter.mp hz).1).1
        change n<K+M*Q at a
        have eq:=repr n hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,?_⟩
        · by_contra! bad
          have q:=Nat.mul_le_mul_left M bad;omega
        · rw [eq];exact (hyp n (Finset.mem_filter.mp hn).1).2.1
      have inj : Set.InjOn delta (F:Set ℕ) := by
        intro n hn y hy eq
        exact (repr n hn).symm.trans ((congrArg (fun i=>z+M*i) eq).trans (repr y hy))
      exact (Finset.card_le_card_of_injOn _ maps inj).trans (unit_progression_bound Q z M (two_pow_nonthree _))
    · have emp:F=∅:=Finset.not_nonempty_iff_eq_empty.mp non
      change F.card≤_;simp [emp]
  calc
    _ = ∑r∈W,(S.filter (fun n=>n%M=r)).card := Finset.card_eq_sum_card_fiberwise project
    _ ≤ ∑_∈W,(Q-Q/3) := Finset.sum_le_sum fiber
    _ = _ := by simp [W,M,badWord_card,Nat.mul_comm]
end CollatzLib.CycleShape
