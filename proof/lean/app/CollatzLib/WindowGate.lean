import CollatzLib.CensusStep
namespace CollatzLib.CycleShape

theorem good_hop_height {X Y t d n : ℕ} (nx:n<X) (new_:NewOdd n)
    (share:shortCount (t+1) n≤d)
    (height:2^d*3^d*X+3^d*2^(t+1)≤2^d*2^(t+1)*Y) : hopIter d n<Y := by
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

/-- Count only the points whose fixed-hop image really remains ABOVE Y.
Separate successive source-height windows so small starts are tested
against appropriately shorter binary prefixes. -/
def BadQuota (L X Y d E : ℕ) := ∀S : Finset ℕ,
  (∀n∈S,L≤n ∧ n<X ∧ NewOdd n ∧ Y≤hopIter d n) → S.card≤E

theorem BadQuota.window {L X Y t d Q : ℕ}
    (cover : X≤L+2^(t+1)*Q)
    (height : 2^d*3^d*X+3^d*2^(t+1)≤2^d*2^(t+1)*Y) :
    BadQuota L X Y d ((Q-Q/3)*badWordCount t d) := by
  intro S all_
  apply binary_window_count t d Q L S
  · intro n hn;obtain ⟨lo,x,_⟩:=all_ n hn;exact ⟨lo,x.trans_le cover⟩
  · intro n hn;obtain ⟨_,x,nw,fail⟩:=all_ n hn
    refine ⟨nw.1,nw.nontriple,?_⟩
    by_contra! small;exact (not_lt_of_ge fail) (good_hop_height x nw small height)

theorem BadQuota.merge {L J X Y d E F : ℕ} (a:BadQuota L J Y d E)
    (b:BadQuota J X Y d F) : BadQuota L X Y d (E+F) := by
  intro S all_
  let l:=S.filter (fun n=>n<J)
  let u:=S.filter (fun n=>¬n<J)
  have p:=a l (by intro n hn;obtain ⟨hs,low⟩:=Finset.mem_filter.mp hn
                  exact ⟨(all_ n hs).1,low,(all_ n hs).2.2⟩)
  have q:=b u (by intro n hn;obtain ⟨hs,hi⟩:=Finset.mem_filter.mp hn
                  exact ⟨Nat.le_of_not_gt hi,(all_ n hs).2⟩)
  have eq:l.card+u.card=S.card:=Finset.card_filter_add_card_filter_not _
  omega

theorem BadQuota.weaken {L X Y d E F : ℕ} (a:BadQuota L X Y d E) (h:E≤F) : BadQuota L X Y d F :=
  fun _ b=>(a _ b).trans h

theorem OddCensus.transfer {X Y d E F : ℕ} (prior : OddCensus Y F)
    (bad : BadQuota 0 X Y d E) : OddCensus X (F+E) := by
  classical
  intro S all_
  let g:=S.filter (fun n=>hopIter d n<Y)
  let b:=S.filter (fun n=>¬hopIter d n<Y)
  have hi:=bad b (by intro n hn;obtain ⟨ns,too⟩:=Finset.mem_filter.mp hn
                     exact ⟨Nat.zero_le _,(all_ n ns).1,(all_ n ns).2,Nat.le_of_not_gt too⟩)
  let I:=g.image (hopIter d)
  have lo:=prior I (by intro z hz;obtain ⟨n,ng,rfl⟩:=Finset.mem_image.mp hz
                       obtain ⟨ns,small⟩:=Finset.mem_filter.mp ng
                       exact ⟨small,(all_ n ns).2.hopClosed d⟩)
  have inj : Set.InjOn (hopIter d) (g:Set ℕ) := by
    intro n hn m hm eq
    have a:=(all_ _ (Finset.mem_filter.mp hn).1).2
    have c:=(all_ _ (Finset.mem_filter.mp hm).1).2
    exact hop_inj_periodic a.periodic c.periodic a.1 c.1 eq
  have size:I.card=g.card:=Finset.card_image_of_injOn inj
  have part:g.card+b.card=S.card:=Finset.card_filter_add_card_filter_not _
  omega
end CollatzLib.CycleShape
