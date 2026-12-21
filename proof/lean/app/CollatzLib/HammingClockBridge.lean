import CollatzLib.HammingCycle
namespace CollatzLib.CycleShape
open Collatz

private def pairedPositions (B x y:Nat):Finset Nat:=
    (Finset.range B).filter (fun j=>shortOdd (shortIter j x)=1 ∧ shortOdd (shortIter j y)=1)

private theorem overlap_identity (B x y:Nat):parityHamming B x y+2*(pairedPositions B x y).card
    =shortCount B x+shortCount B y:=by
  induction B with
  | zero=>simp [parityHamming,shortCount,pairedPositions]
  | succ b ih=>
    rw [parityHamming_append b 1,(short_add b 1 x).2,(short_add b 1 y).2]
    dsimp only [pairedPositions] at ih ⊢
    rw [Finset.card_filter] at ih ⊢
    rw [Finset.sum_range_succ]
    simp only [shortCount,parityHamming,Nat.add_zero]
    have bound (z:Nat):shortOdd z≤1:=by unfold shortOdd;split <;> omega
    rcases (show shortOdd (shortIter b x)=0 ∨ shortOdd (shortIter b x)=1 by have :=bound (shortIter b x);omega) with hx|hx <;>
      rcases (show shortOdd (shortIter b y)=0 ∨ shortOdd (shortIter b y)=1 by have :=bound (shortIter b y);omega) with hy|hy <;>
      simp only [hx,hy,zero_ne_one,one_ne_zero,not_false_eq_true,and_false,false_and,and_self,ite_true,ite_false] <;> omega

private theorem same_weight {x B:Nat}(ret:shortIter B x=x)(k:Nat):
    shortCount B (shortIter k x)=shortCount B x:=by
  have eq:=congrArg (fun j=>shortCount j x) (Nat.add_comm k B)
  change shortCount (k+B) x=shortCount (B+k) x at eq
  rw [(short_add k B x).2,(short_add B k x).2,ret] at eq;omega

private theorem timeStrict {x:Nat}(odd:x%2=1):StrictMono (fun i=>hopTime i x):=by
  intro i j ij
  by_contra! bad
  have s:=shortCount_mono x bad
  rw [(hop_bridge i x odd).2.1,(hop_bridge j x odd).2.1] at s;omega

/-- Disagreements of a shortcut word with its shift cost at most twice the
number of odd departures not matched by the proposed odd-clock translation.
The comparison does not require the periods to be primitive. -/
theorem hamming_clock_bridge {A B x:Nat}(odd:x%2=1)(ret:shortIter B x=x)
    (close:hopTime A x=B)(t h:Nat):
    parityHamming B x (shortIter h x)≤
      2*((Finset.range A).filter (fun i=>hopTime (i+t) x≠hopTime i x+h)).card:=by
  classical
  let err:=(Finset.range A).filter (fun i=>hopTime (i+t) x≠hopTime i x+h)
  let good:=Finset.range A \ err
  have inj:=timeStrict odd
  have sub:good.image (fun i=>hopTime i x)⊆pairedPositions B x (shortIter h x):=by
    intro j mem
    obtain ⟨i,gi,rfl⟩:=Finset.mem_image.mp mem
    obtain ⟨ia,ne⟩:=Finset.mem_sdiff.mp gi
    have inline:hopTime (i+t) x=hopTime i x+h:=by
      by_contra ee;exact ne (Finset.mem_filter.mpr ⟨ia,ee⟩)
    have hit(q:Nat):shortOdd (shortIter (hopTime q x) x)=1:=by
      obtain ⟨it,_,o,_⟩:=hop_bridge q x odd
      simp [it,shortOdd,o]
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (close ▸ inj (Finset.mem_range.mp ia)),hit i,?_⟩
    rw [←(short_add h (hopTime i x) x).1,Nat.add_comm h _,←inline];exact hit _
  have card:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj.injective] at card
  have both:=Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i=>hopTime (i+t) x≠hopTime i x+h) (Finset.range A))
  change good.card+err.card=(Finset.range A).card at both
  rw [Finset.card_range] at both
  have wt:=overlap_identity B x (shortIter h x)
  rw [same_weight ret,←close,(hop_bridge A x odd).2.1] at wt
  rw [close] at wt
  change _≤2*err.card
  omega
end CollatzLib.CycleShape
