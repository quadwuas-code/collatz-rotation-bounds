import CollatzLib.ResidueCensus
import CollatzLib.OddCompression
import CollatzLib.BasinSieve
namespace CollatzLib.CycleShape
open Collatz

def NewOdd (z : ℕ) := z%2=1 ∧ ¬Standard z ∧ ∃k,0<k ∧ iterate k z=z

theorem NewOdd.periodic {z : ℕ} (h : NewOdd z) : ShortPeriodic z := by
  obtain ⟨odd,_,k,kp,ret⟩:=h
  have mem:z∈oddValues k z := by
    cases k with
    | zero => omega
    | succ k => simp [oddValues,odd]
  exact shortPeriodic_odd_member (by omega) kp ret mem

theorem NewOdd.nontriple {z : ℕ} (h : NewOdd z) : z%3≠0 := by
  obtain ⟨odd,_,k,kp,ret⟩:=h
  simpa only [Nat.dvd_iff_mod_eq_zero] using cycle_avoids_three (by omega) kp ret

theorem NewOdd.hopClosed {z : ℕ} (h : NewOdd z) (r : ℕ) : NewOdd (hopIter r z) := by
  obtain ⟨odd,ns,k,kp,ret⟩:=h
  obtain ⟨br,_,od,_⟩:=hop_bridge r z odd
  obtain ⟨j,raw⟩:=short_is_raw (hopTime r z) z
  have eq:=raw.trans br
  refine ⟨od,?_,k,kp,?_⟩
  · intro st;exact ns (standard_of_eventual kp ret (by rw [eq];exact st : Standard (iterate j z)))
  · rw [←eq,←iter_add,Nat.add_comm,iter_add,ret]

def OddCensus (X cap : ℕ) := ∀ S : Finset ℕ,(∀n∈S,n<X ∧ NewOdd n) → S.card≤cap

theorem OddCensus.base {X : ℕ} (base : ∀n,0<n → n<X → ∃j,iterate j n=1) : OddCensus X 0 := by
  intro S all_;by_contra! pos
  obtain ⟨n,hn⟩:=Finset.card_pos.mp pos
  obtain ⟨small,odd,ns,k,kp,ret⟩:=all_ n hn
  obtain ⟨j,one⟩:=base n (by omega) small
  exact ns (standard_of_eventual kp ret (Or.inl one))

theorem OddCensus.weaken {X k K : ℕ} (h : OddCensus X k) (le:k≤K) : OddCensus X K :=
  fun S p=>(h S p).trans le

/-- A fixed odd-hop map carries the good part into a smaller height box.
Its image remains in the SAME cycle; keep the image membership for shell
bounds on invariant finite families, not merely one global census. -/
theorem census_extract {X Y t d Q : ℕ} (cover : X≤2^(t+1)*Q)
    (height : 2^d*3^d*X+3^d*2^(t+1)≤2^d*2^(t+1)*Y)
    (S : Finset ℕ) (members : ∀n∈S,n<X ∧ NewOdd n) :
    ∃I : Finset ℕ,(∀y∈I,y<Y ∧ NewOdd y ∧ ∃n∈S,hopIter d n=y) ∧
      S.card≤I.card+(Q-Q/3)*badWordCount t d := by
  classical
  let g:=S.filter (fun n=>shortCount (t+1) n≤d)
  let b:=S.filter (fun n=>¬shortCount (t+1) n≤d)
  have part:g.card+b.card=S.card:=Finset.card_filter_add_card_filter_not _
  have bad:b.card≤(Q-Q/3)*badWordCount t d := binary_bad_count t d Q b
    (fun n hn=>(members _ (Finset.mem_filter.mp hn).1).1.trans_le cover)
    (fun n hn=>let h:=(members _ (Finset.mem_filter.mp hn).1).2
               ⟨h.1,h.nontriple,Nat.lt_of_not_ge (Finset.mem_filter.mp hn).2⟩)
  let image:=g.image (hopIter d)
  have inj : Set.InjOn (hopIter d) (g:Set ℕ) := by
    intro n hn m hm eq
    have a:=(members _ (Finset.mem_filter.mp hn).1).2
    have c:=(members _ (Finset.mem_filter.mp hm).1).2
    exact hop_inj_periodic a.periodic c.periodic a.1 c.1 eq
  refine ⟨image,?_,?_⟩
  · intro y hy
    obtain ⟨n,ng,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨inS,share⟩:=Finset.mem_filter.mp ng
    obtain ⟨nx,new_⟩:=members n inS
    refine ⟨?_,new_.hopClosed d,n,inS,rfl⟩
    let T:=t+1
    let H:=hopTime d n
    let w:=hopIter d n
    have hl:T≤H:=hopTime_char new_.1 share
    have h:=hop_height d n new_.1
    change 2^d*2^H*(w+1)≤2^d*3^d*n+3^d*2^H at h
    have ex : 2^H=2^T*2^(H-T) := by rw [←pow_add,Nat.add_sub_of_le hl]
    let U:=2^(H-T)
    have up:0<U:=Nat.two_pow_pos _
    have nxu:n≤X*U := nx.le.trans (Nat.le_mul_of_pos_right _ up)
    have bound := Nat.mul_le_mul_left (2^d*3^d) nxu
    have hhi := Nat.mul_le_mul_right U height
    change 2^H=2^T*U at ex;rw [ex] at h
    change (2^d*3^d*X+3^d*2^T)*U≤(2^d*2^T*Y)*U at hhi
    have y : 2^d*(2^T*U)*(w+1)≤2^d*(2^T*U)*Y := by nlinarith only [h,bound,hhi]
    exact (Nat.mul_le_mul_left_iff (Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) up))).mp y
  · rw [←part];dsimp only [image];rw [Finset.card_image_of_injOn inj];omega

theorem OddCensus.gate {X Y t d Q old : ℕ} (prior : OddCensus Y old)
    (cover : X≤2^(t+1)*Q)
    (height : 2^d*3^d*X+3^d*2^(t+1)≤2^d*2^(t+1)*Y) :
    OddCensus X (old+(Q-Q/3)*badWordCount t d) := by
  intro S members
  obtain ⟨I,props,size⟩:=census_extract cover height S members
  exact size.trans (Nat.add_le_add_right (prior I (fun y hy=>⟨(props y hy).1,(props y hy).2.1⟩)) _)

end CollatzLib.CycleShape
