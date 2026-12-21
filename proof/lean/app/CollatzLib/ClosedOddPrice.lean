import CollatzLib.OddSeam
namespace CollatzLib.CycleShape.ValuationDistance
open Collatz RankRate TurnSpread

private theorem mismatched_place {a x y:Nat}(ap:0<a)(ox:x%2=1)(oy:y%2=1)
    (rx:hopIter a x=x)(ry:hopIter a y=y)(ne:x≠y):
    ∃i,i<a ∧ hopExp (hopIter i x)≠hopExp (hopIter i y):=by
  by_contra! no
  have same:=word_agrees no
  have ax:=word_affine (oddWord_follows a x ox)
  have ay:=word_affine (oddWord_follows a y oy)
  rw [←same] at ay;rw [ry] at ay;rw [rx] at ax
  let Q:=2^clock (oddWord a x);let P:=3^a;let C:=TurnSpread.offset (oddWord a x)
  rw [oddWord_length] at ax ay
  change Q*x=P*x+C at ax;change Q*y=P*y+C at ay
  have dil:=hop_strict_dilation ap x;rw [rx] at dil
  have xp:0<x:=by omega
  have gap:P<Q:=by dsimp only [P,Q];rw [oddWord_clock a x ox];exact (Nat.mul_lt_mul_right xp).mp dil
  rcases lt_or_gt_of_ne ne with lt|lt
  · have f:Q*(y-x)=P*(y-x):=by rw [Nat.mul_sub,Nat.mul_sub];omega
    exact (Nat.mul_lt_mul_of_pos_right gap (by omega:0<y-x)).ne f.symm
  · have f:Q*(x-y)=P*(x-y):=by rw [Nat.mul_sub,Nat.mul_sub];omega
    exact (Nat.mul_lt_mul_of_pos_right gap (by omega:0<x-y)).ne f.symm

/-- Sharp cyclic charging: the initial and final matching portions use
coprime powers of the *same* difference at the seam. Exactly s tolls
suffice, rather than s+1 as for an arbitrary finite interval. -/
private theorem closing_price {a x y:Nat}{h:ℝ}(ap:0<a)(ox:x%2=1)(oy:y%2=1)
    (ret:(hopIter a x=x ∧ hopIter a y=y) ∨ (hopIter a x=y ∧ hopIter a y=x))
    (has:∃i,i<a ∧ hopExp (hopIter i x)≠hopExp (hopIter i y))
    (sep:∀j,hopIter j x≠hopIter j y)(cx:bits x≤h)(cy:bits y≤h):
    let s:=oddHamming a x y;(alpha-1)*a+(h+1)≤alpha^s*(h+1):=by
  classical
  obtain ⟨i,il,idiff⟩:=has
  let S:Finset Nat:=(Finset.range a).filter (fun j=>hopExp (hopIter j x)≠hopExp (hopIter j y))
  have sn:S.Nonempty:=⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr il,idiff⟩⟩
  let m:=S.max' sn;let q:=m+1;let T:=a-q
  have mm:=Finset.mem_filter.mp (Finset.max'_mem S sn)
  have ma:m<a:=Finset.mem_range.mp mm.1
  have diff:hopExp (hopIter m x)≠hopExp (hopIter m y):=mm.2
  have qa:q≤a:=ma
  have qT:q+T=a:=Nat.add_sub_of_le qa
  have end_:EndsMismatch q x y:=by intro j je;dsimp only [q] at je;simpa only [Nat.succ.inj je] using diff
  let u:=hopIter q x;let v:=hopIter q y
  have post:oddWord T u=oddWord T v:=by
    apply word_agrees;intro j jl
    dsimp only [u,v];rw [←(hop_chain ..).1,←(hop_chain ..).1]
    by_contra bad
    have jq:q+j<a:=by omega
    have mem:q+j ∈ S:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr jq,bad⟩
    have max_:q+j ≤ m:=Finset.le_max' S (q+j) mem
    dsimp only [q] at max_;omega
  have ux:hopIter T u=hopIter a x:=by dsimp [u];rw [←(hop_chain ..).1,qT]
  have vy:hopIter T v=hopIter a y:=by dsimp [v];rw [←(hop_chain ..).1,qT]
  let L:=leadOdd q x y
  obtain ⟨lp,pre,more⟩:=odd_lead_facts q x y
  change L≤q at lp
  have lq:L<q:=by by_contra! big;have h:=zero_of_full end_ (by change L=q;omega);dsimp only [q] at h;omega
  have bind:((L+T:Nat):ℝ)<h:=by
    rcases ret with ⟨rx,ry⟩|⟨rx,ry⟩
    · exact seam_bits (sep 0) cx cy ox oy (hop_bridge q x ox).2.2.1 (hop_bridge q y oy).2.2.1 (ux.trans rx) (vy.trans ry) pre post
    · exact seam_bits (sep 0) cx cy ox oy (hop_bridge q y oy).2.2.1 (hop_bridge q x ox).2.2.1 (vy.trans ry) (ux.trans rx) pre post.symm
  let t:=L+1;let H:=h+(alpha-1)*(t+T)
  let d:=oddHamming a x y
  have g:0<alpha-1:=by linarith [alpha_laws.1]
  have tq:t≤q:=lq
  have dt:=more lq
  change oddHamming q x y=1+oddHamming (q-t) (hopIter t x) (hopIter t y) at dt
  have part:=ham_append q T x y;rw [qT] at part
  have lo:oddHamming q x y≤d:=by dsimp only [d];omega
  have pos:0<d:=by omega
  have sub:EndsMismatch (q-t) (hopIter t x) (hopIter t y):=by
    intro j je;rw [←(hop_chain ..).1,←(hop_chain ..).1];exact end_ (t+j) (by omega)
  have add:(0:ℝ)≤(alpha-1)*T:=mul_nonneg g.le (Nat.cast_nonneg ..)
  have ne:=through_price (d-1) (q-t) (hopIter t x) (hopIter t y) H
    (hop_bridge t x ox).2.2.1 (hop_bridge t y oy).2.2.1 (fun j=>by simpa only [←(hop_chain ..).1] using sep (t+j))
    ((odd_bits_iter x t ox).trans (by dsimp only [H];linarith only [cx,add]))
    ((odd_bits_iter y t oy).trans (by dsimp only [H];linarith only [cy,add])) (by omega) sub
  have tv:(t:ℝ)+T≤h+1:=by dsimp only [t];push_cast at bind ⊢;linarith
  have hm:H+1≤alpha*(h+1):=by have z:=mul_le_mul_of_nonneg_left tv g.le;dsimp [H];nlinarith only [z]
  have sc:=mul_le_mul_of_nonneg_left hm (show 0≤alpha^(d-1) by have :=alpha_laws.1;positivity)
  rw [Nat.cast_sub tq] at ne
  have pr:alpha^d=alpha^(d-1)*alpha:=by conv_lhs=>rw [show d=d-1+1 by omega,pow_succ]
  change (alpha-1)*(a:ℝ)+(h+1)≤alpha^d*(h+1)
  have av:(q:ℝ)+T=(a:ℝ):=by exact_mod_cast qT
  rw [pr];dsimp only [H] at ne;nlinarith only [ne,sc,congrArg (fun v:ℝ=>(alpha-1)*v) av]
theorem closed_odd_price {a x y:Nat}{h:ℝ}(ap:0<a)(ox:x%2=1)(oy:y%2=1)
    (rx:hopIter a x=x)(ry:hopIter a y=y)(sep:∀j,hopIter j x≠hopIter j y)(cx:bits x≤h)(cy:bits y≤h):
    let s:=oddHamming a x y;(alpha-1)*a+(h+1)≤alpha^s*(h+1):=
  closing_price ap ox oy (Or.inl ⟨rx,ry⟩) (mismatched_place ap ox oy rx ry (sep 0)) sep cx cy

/-- A synchronized pair need only return unordered: for the half-period
shift charge half the number of disagreements over half the orbit. -/
theorem swapped_odd_price {a x y:Nat}{h:ℝ}(ap:0<a)(ox:x%2=1)(oy:y%2=1)
    (rx:hopIter a x=y)(ry:hopIter a y=x)(sep:∀j,hopIter j x≠hopIter j y)(cx:bits x≤h)(cy:bits y≤h):
    let s:=oddHamming a x y;(alpha-1)*a+(h+1)≤alpha^s*(h+1):=by
  apply closing_price ap ox oy (Or.inr ⟨rx,ry⟩) _ sep cx cy
  by_contra! no
  have same:=word_agrees no
  have ax:=word_affine (oddWord_follows a x ox);have ay:=word_affine (oddWord_follows a y oy)
  rw [←same,ry] at ay;rw [rx] at ax
  let Q:=2^clock (oddWord a x);let P:=3^(oddWord a x).length;let C:=TurnSpread.offset (oddWord a x)
  change Q*y=P*x+C at ax;change Q*x=P*y+C at ay
  have qp:0<Q:=by dsimp only [Q];positivity
  have pp:0<P:=by dsimp only [P];positivity
  rcases lt_or_gt_of_ne (sep 0) with less|less
  · have l:x<y:=less;have u:=Nat.mul_lt_mul_of_pos_left l qp;have v:=Nat.mul_lt_mul_of_pos_left l pp;omega
  · have l:y<x:=less;have u:=Nat.mul_lt_mul_of_pos_left l qp;have v:=Nat.mul_lt_mul_of_pos_left l pp;omega
end CollatzLib.CycleShape.ValuationDistance
