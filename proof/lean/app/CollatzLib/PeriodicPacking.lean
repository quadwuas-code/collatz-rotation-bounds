import CollatzLib.AcceleratedMass
namespace CollatzLib.CycleShape
open Collatz

def ShortPeriodic (x : ℕ) := ∃p,0<p ∧ shortIter p x=x

private theorem short_mul_period {p x : ℕ} (eq : shortIter p x=x) (j : ℕ) :
    shortIter (j*p) x=x := by
  induction j with
  | zero => simp [shortIter]
  | succ j ih => rw [Nat.succ_mul,(short_add ..).1,ih,eq]

/-- Forward iteration is injective on the union of all periodic orbits,
irrespective of whether the two periods are equal. -/
theorem short_inj_periodic (t : ℕ) {x y : ℕ} (px : ShortPeriodic x) (py : ShortPeriodic y)
    (same : shortIter t x=shortIter t y) : x=y := by
  obtain ⟨p,hp,ep⟩:=px;obtain ⟨q,hq,eq⟩:=py
  let K:=t*(p*q)
  have big : t≤K := Nat.le_mul_of_pos_right _ (Nat.mul_pos hp hq)
  have X : shortIter K x=x := by rw [show K=(t*q)*p by dsimp [K];ring,short_mul_period ep]
  have Y : shortIter K y=y := by rw [show K=(t*p)*q by dsimp [K];ring,short_mul_period eq]
  have h:=congrArg (shortIter (K-t)) same
  change shortIter (K-t) (shortIter t x)=shortIter (K-t) (shortIter t y) at h
  rwa [←(short_add ..).1,←(short_add ..).1,Nat.add_sub_of_le big,X,Y] at h

/-- A quantitative zero-density bound for the union of ALL accelerated
periodic points: among n<32^r, the fraction is at most 3·(243/256)^r.
No conjecture and no bound on the period of these points is used. -/
theorem periodic_packing (r : ℕ) (S : Finset ℕ)
    (range_ : ∀n∈S,n<32^r) (per : ∀n∈S,ShortPeriodic n) :
    8^r*S.card≤3*243^r := by
  classical
  let X:=32^r
  let t:=5*r
  let g:=S.filter (fun n=>shortCount t n≤3*r)
  let b:=S.filter (fun n=>¬shortCount t n≤3*r)
  have part : g.card+b.card=S.card:=Finset.card_filter_add_card_filter_not _
  have h32 : 2^t=X := by dsimp [t,X];rw [pow_mul];rfl
  have h243 : 3^t=243^r := by dsimp [t];rw [pow_mul];rfl
  have h27 : 3^(3*r)=27^r := by rw [pow_mul];rfl
  have h8 : 2^(3*r)=8^r := by rw [pow_mul];rfl
  have xp : 0<X:=Nat.pow_pos (by decide)
  have incl : b⊆Finset.range (2^t) := by
    intro n hn;rw [Finset.mem_range,h32];exact range_ n (Finset.mem_filter.mp hn).1
  have bad : 8^r*b.card≤243^r := calc
    _ = ∑_∈b,8^r := by simp [Nat.mul_comm]
    _ ≤ ∑n∈b,2^shortCount t n := by
      apply Finset.sum_le_sum;intro n hn
      rw [←h8];exact Nat.pow_le_pow_right (by decide) (by have h:=(Finset.mem_filter.mp hn).2;omega)
    _ ≤ ∑n∈Finset.range (2^t),2^shortCount t n := Finset.sum_le_sum_of_subset_of_nonneg incl (by intros;exact Nat.zero_le _)
    _ = _ := by simpa [h243] using short_moment t 0
  let H:=27^r+8^r
  have maps : Set.MapsTo (shortIter t) (g:Set ℕ) (Finset.range H:Set ℕ) := by
    intro n hn
    have ⟨ins,small⟩:=Finset.mem_filter.mp hn
    have nx:=range_ _ ins
    have o:=Nat.pow_le_pow_right (by decide : 0<3) small
    rw [h27] at o
    have original:=short_height t n;rw [h32,h243] at original
    have extra : 243^r≤X*8^r := by
      dsimp [X];rw [←mul_pow];exact Nat.pow_le_pow_left (by decide) _
    have cut0 := (Nat.mul_le_mul o nx.le)
    change _≤27^r*X at cut0
    have cut : X*(shortIter t n+1)≤X*H := by
      dsimp [H];nlinarith only [original,cut0,extra]
    have h:=(Nat.mul_le_mul_left_iff xp).mp cut
    exact Finset.mem_range.mpr h
  have inj : Set.InjOn (shortIter t) (g:Set ℕ) := by
    intro x hx y hy same
    exact short_inj_periodic t (per x (Finset.mem_filter.mp hx).1) (per y (Finset.mem_filter.mp hy).1) same
  have bound:=Finset.card_le_card_of_injOn _ maps inj
  rw [Finset.card_range] at bound
  have good : 8^r*g.card≤2*243^r := calc
    _ ≤ 8^r*H := Nat.mul_le_mul_left _ bound
    _ = (8*27)^r+(8*8)^r := by dsimp [H];rw [Nat.mul_add,←mul_pow,←mul_pow];rfl
    _ ≤ _ := by have a:=Nat.pow_le_pow_left (by decide : 8*27≤243) r
                have b:=Nat.pow_le_pow_left (by decide : 8*8≤243) r
                omega
  rw [←part,Nat.mul_add];omega

/-- Compress the raw trace into one accelerated step per halving. A path
ending at an odd state has no unpaired terminal 3n+1 step. -/
theorem compress_odd_end : ∀ (k n : ℕ), iterate k n%2=1 →
    shortIter (halves (trace k n)) n=iterate k n
  | 0,_,_ => rfl
  | k+1,n,arr => by
    by_cases even : n%2=0
    · have e : shortStep n=step n := by simp [shortStep,step,even]
      simp only [trace,even,ite_true,halves,shortIter,e,iterate]
      exact compress_odd_end k (step n) arr
    · have h : step n%2=0 := by simp [step,even];omega
      have e : shortStep n=step (step n) := by rw [step,if_pos h];simp [shortStep,step,even]
      cases k with
      | zero => change step n%2=1 at arr;omega
      | succ k =>
        simp only [trace,even,ite_false,h,ite_true,halves,shortIter,e,iterate]
        exact compress_odd_end k (step (step n)) arr

theorem shortPeriodic_odd_member {n k z : ℕ} (hn : 0<n) (hk : 0<k)
    (ret : iterate k n=n) (mem : z∈oddValues k n) : ShortPeriodic z := by
  obtain ⟨j,_,hj,odd⟩:=oddValues_mem mem
  have cyc : iterate k z=z := by rw [←hj,←iter_add,Nat.add_comm,iter_add,ret]
  have pos : 0<z := hj ▸ iter_pos j hn
  have gap:=pow_gap pos hk cyc
  have h : 0<halves (trace k z) := by
    by_contra! zero
    have e:halves (trace k z)=0:=by omega
    rw [e,pow_zero] at gap
    exact (not_lt_of_ge (Nat.one_le_pow _ _ (by decide))) gap
  exact ⟨_,h,(compress_odd_end k z (by rw [cyc];exact odd)).trans cyc⟩

end CollatzLib.CycleShape
