import CollatzLib.CensusStep
import CollatzLib.PeriodicHarmonic
namespace CollatzLib.CycleShape

noncomputable def clippedRecip (X n : ℕ) : ℝ := max 0 ((1:ℝ)/n-1/X)

def GridScore (P X h : ℕ) := ∀ S : Finset ℕ,(∀n∈S,NewOdd n) →
  ∑n∈S,clippedRecip X n ≤ (h:ℝ)/P

theorem GridScore.base {P X : ℕ} (xp : 0<X) (none : OddCensus X 0) : GridScore P X 0 := by
  intro S new_
  have zero (n : ℕ) (hn:n∈S) : clippedRecip X n=0 := by
    have le:X≤n := by
      by_contra! small
      have f:=none {n} (by intro m hm; have eq : m=n:=Finset.mem_singleton.mp hm;rw [eq];exact ⟨small,new_ n hn⟩)
      simp at f
    have b : (1:ℝ)/n≤1/X := one_div_le_one_div_of_le (by exact_mod_cast xp) (by exact_mod_cast le)
    exact max_eq_left (sub_nonpos.mpr b)
  rw [Finset.sum_eq_zero zero];simp

theorem GridScore.advance {P X Y h extra cap : ℕ} (pp : 0<P) (xp : 0<X) (xy:X≤Y)
    (old : GridScore P X h) (bound : OddCensus Y cap)
    (budget : P*cap*(Y-X)≤extra*X*Y) : GridScore P Y (h+extra) := by
  classical
  intro S new_
  have x0:0<(X:ℝ):=by exact_mod_cast xp
  have y0:0<(Y:ℝ):=by exact_mod_cast xp.trans_le xy
  have p0:0<(P:ℝ):=by exact_mod_cast pp
  let W:=S.filter (fun n=>n<Y)
  have count:W.card≤cap:=bound W (fun n hn=>⟨(Finset.mem_filter.mp hn).2,new_ n (Finset.mem_filter.mp hn).1⟩)
  let diff:ℝ:=1/(X:ℝ)-1/(Y:ℝ)
  have dp:0≤diff:=sub_nonneg.mpr (one_div_le_one_div_of_le x0 (by exact_mod_cast xy))
  have term (n : ℕ) (hn:n∈S) : clippedRecip Y n≤clippedRecip X n+(if n<Y then diff else 0) := by
    by_cases inside:n<Y
    · rw [if_pos inside]
      unfold clippedRecip;apply max_le
      · exact add_nonneg (le_max_left _ _) dp
      · have orig:=le_max_right (0:ℝ) ((1:ℝ)/n-1/X);dsimp [diff];linarith
    · rw [if_neg inside,add_zero]
      have r: (1:ℝ)/n≤1/Y:=one_div_le_one_div_of_le y0 (by exact_mod_cast Nat.le_of_not_gt inside)
      unfold clippedRecip;rw [max_eq_left (sub_nonpos.mpr r)];exact le_max_left _ _
  have rbud:(P:ℝ)*cap*((Y:ℝ)-X)≤(extra:ℝ)*X*Y := by
    rw [←Nat.cast_sub xy];exact_mod_cast budget
  have delta : (cap:ℝ)*diff≤(extra:ℝ)/P := by
    dsimp [diff];field_simp <;> nlinarith only [rbud]
  calc
    _ ≤ ∑n∈S,(clippedRecip X n+(if n<Y then diff else 0)) := Finset.sum_le_sum term
    _ = (∑n∈S,clippedRecip X n)+(W.card:ℝ)*diff := by
      rw [Finset.sum_add_distrib,←Finset.sum_filter];simp [W]
    _ ≤ (h:ℝ)/P+(extra:ℝ)/P := add_le_add (old S new_) ((mul_le_mul_of_nonneg_right (by exact_mod_cast count) dp).trans delta)
    _ = _ := by push_cast;ring

theorem GridScore.finish {P X h cap : ℕ} {H : ℝ} (xp:0<X)
    (tail : ∀u : Finset ℕ,(∀n∈u,X≤n) → (∀n∈u,NewOdd n) → ∑n∈u,(1:ℝ)/n≤H)
    (score:GridScore P X h) (bound:OddCensus X cap) (S : Finset ℕ) (new_:∀n∈S,NewOdd n) :
    ∑n∈S,(1:ℝ)/n≤(h:ℝ)/P+(cap:ℝ)/X+H := by
  classical
  let l:=S.filter (fun n=>n<X)
  let u:=S.filter (fun n=>¬n<X)
  have count:l.card≤cap:=bound l (fun n hn=>⟨(Finset.mem_filter.mp hn).2,new_ n (Finset.mem_filter.mp hn).1⟩)
  have low : ∑n∈l,(1:ℝ)/n≤(h:ℝ)/P+(cap:ℝ)/X := by
    calc
      _ ≤ ∑n∈l,(clippedRecip X n+1/(X:ℝ)) := by
        apply Finset.sum_le_sum;intro n _
        have b:=le_max_right (0:ℝ) ((1:ℝ)/n-1/X);unfold clippedRecip;linarith
      _ = (∑n∈l,clippedRecip X n)+(l.card:ℝ)/X := by rw [Finset.sum_add_distrib];simp [div_eq_mul_inv]
      _ ≤ _ := add_le_add (score l (fun n hn=>new_ n (Finset.mem_filter.mp hn).1))
        (div_le_div_of_nonneg_right (by exact_mod_cast count) (by positivity))
  have high:=tail u
    (fun n hn=>Nat.le_of_not_gt (Finset.mem_filter.mp hn).2)
    (fun n hn=>new_ n (Finset.mem_filter.mp hn).1)
  have sum : (∑n∈l,(1:ℝ)/n)+(∑n∈u,(1:ℝ)/n)=∑n∈S,(1:ℝ)/n := Finset.sum_filter_add_sum_filter_not _ _ _
  rw [←sum];exact add_le_add low high
end CollatzLib.CycleShape
