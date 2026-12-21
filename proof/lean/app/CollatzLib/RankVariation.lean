import CollatzLib.RankWordBridge
namespace CollatzLib.CycleShape.RankCost
open Collatz

def rises (A:Nat)(d:Nat→Int):Finset Nat:=(Finset.range A).filter (fun r=>d r<d ((r+1)%A))
private theorem step_sum (f:Nat→Int)(n:Nat):
    (∑r∈Finset.range n,(f (r+1)-f r))=f n-f 0:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Finset.sum_range_succ,ih];ring

private theorem count_indicator (n:Nat)(p:Nat→Prop)[DecidablePred p]:
    (∑r∈Finset.range n,if p r then (1:Int) else 0)=((Finset.range n).filter p).card:=by
  rw [Finset.card_filter];push_cast
  apply Finset.sum_congr rfl
  intro i _;by_cases e:p i <;> simp [e]

/-- Even if there is a huge negative jump, one full rank circle of an
integer height function has zero net change: the number of downward
breaks cannot exceed the sum of positive jump sizes. Here W bounds
individual *upward* jumps, not the size or range of the whole profile. -/
theorem variation_price {A W:Nat}(d:Nat→Int)
    (up:∀r, r< A→d ((r+1)%A) ≤ d r+(W:Int)):
    (changes A d).card ≤ (rises A d).card*(W+1):=by
  classical
  let f:=fun r:Nat=>d (r%A)
  let jump:=fun r:Nat=>d ((r+1)%A)≠d r
  let rise:=fun r:Nat=>d r<d ((r+1)%A)
  have tel:(∑r∈Finset.range A,(f (r+1)-f r))=0:=by rw [step_sum];simp [f]
  have term (r:Nat)(rr:r< A):
      (if jump r then (1:Int) else 0)+(f (r+1)-f r) ≤ (if rise r then (1:Int) else 0)*(W+1):=by
    dsimp only [jump,rise,f];rw [Nat.mod_eq_of_lt rr]
    have bound:=up r rr;clear up
    split <;> split <;> simp only [one_mul,zero_mul] <;> omega
  have c: (∑r∈Finset.range A,((if jump r then (1:Int) else 0)+(f (r+1)-f r))) ≤
      (∑r∈Finset.range A,(if rise r then (1:Int) else 0))*(W+1):=by
    rw [Finset.sum_mul];apply Finset.sum_le_sum;intro r hr;exact term r (Finset.mem_range.mp hr)
  rw [Finset.sum_add_distrib,tel,add_zero,count_indicator,count_indicator] at c
  change ((changes A d).card:Int) ≤ (rises A d).card*(W+1) at c
  exact_mod_cast c

theorem unit_shift_exists {A B:Nat}(ap:1< A)(below:A< B)(cop:A.Coprime B):
    ∃t h:Nat,0< t ∧ t< A ∧ 0< h ∧ h< B ∧ B*t=A*h+1:=by
  obtain ⟨t,tl,te⟩:=Nat.exists_mul_mod_eq_one_of_coprime cop.symm ap
  have tp:0< t:=by by_contra! n;rw [show t=0 by omega] at te;simp at te
  have eq:=Nat.mod_add_div (B*t) A
  rw [te] at eq
  refine ⟨t,B*t/A,tp,tl,?_,?_,by omega⟩
  · apply Nat.div_pos _ (by omega)
    exact below.le.trans (Nat.le_mul_of_pos_right B tp)
  · apply (Nat.div_lt_iff_lt_mul (by omega:0< A)).mpr
    exact Nat.mul_lt_mul_of_pos_left tl (by omega)

theorem rank_rise_hamming {A B x t h W:Nat}(ap:0< A)(odd:x%2=1)(ret:shortIter B x=x)
    (time:hopTime A x=B)(unit:B*t=A*h+1)
    (up:∀r, r< A→profile A B x t ((r+1)%A) ≤ profile A B x t r+(W:Int)):
    parityHamming B x (shortIter h x)≤2*(1+(rises A (profile A B x t)).card*(W+1)):=by
  have hw:=rank_word_bridge ap odd ret time unit
  have v:=variation_price _ up
  omega
end CollatzLib.CycleShape.RankCost
