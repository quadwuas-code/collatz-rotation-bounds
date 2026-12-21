import CollatzLib.PhaseStripPacking
namespace CollatzLib.CycleShape
open Collatz

def shortcutOddSet (B x:ℕ):Finset ℕ:=
  ((Finset.range B).filter fun i=>shortIter i x%2=1).image fun i=>shortIter i x

private theorem odd_index_count (B x:ℕ):
    ((Finset.range B).filter fun i=>shortIter i x%2=1).card=shortCount B x:=by
  rw [Finset.card_filter]
  induction B with
  | zero=>simp [shortCount]
  | succ B ih=>
    rw [Finset.sum_range_succ,(short_add B 1 x).2,ih]
    simp only [shortCount,Nat.add_zero,shortOdd]
    by_cases e:shortIter B x%2=0
    · simp [e]
    · have o:shortIter B x%2=1:=by omega
      simp [o]

theorem shortcutOddSet_card {B x:ℕ} (ret:shortIter B x=x)
    (first:∀s,0<s → s<B → shortIter s x≠x):
    (shortcutOddSet B x).card=shortCount B x:=by
  unfold shortcutOddSet
  rw [Finset.card_image_of_injOn]
  · exact odd_index_count B x
  · intro i ih j jh eq
    exact phase_inj ret first (Finset.mem_range.mp (Finset.mem_filter.mp ih).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp jh).1) eq

private theorem short_reps {B x:ℕ} (ret:shortIter B x=x) (k:ℕ):shortIter (k*B) x=x:=by
  induction k with
  | zero=>simp [shortIter]
  | succ k ih=>rw [Nat.succ_mul,(short_add ..).1,ih,ret]

theorem short_wrapped {B x:ℕ} (ret:shortIter B x=x) (j:ℕ):
    shortIter (j%B) x=shortIter j x:=by
  calc
    _=shortIter (j%B) (shortIter (j/B*B) x):=by rw [short_reps ret]
    _=shortIter (j/B*B+j%B) x:=(short_add ..).1.symm
    _=shortIter j x:=by rw [Nat.div_add_mod']

theorem shortcutOddSet_odd {B x y:ℕ} (mem:y∈shortcutOddSet B x):y%2=1:=by
  obtain ⟨i,h,rfl⟩:=Finset.mem_image.mp mem;exact (Finset.mem_filter.mp h).2

theorem shortcutOddSet_closed {B x:ℕ} (bp:0<B) (ret:shortIter B x=x):HopClosed (shortcutOddSet B x):=by
  intro y mem j
  have odd:=shortcutOddSet_odd mem
  obtain ⟨i,old,eq⟩:=Finset.mem_image.mp mem
  let p:=i+hopTime j y
  have path:shortIter (p%B) x=hopIter j y:=by
    rw [short_wrapped ret p];dsimp [p];rw [(short_add ..).1,eq];exact (hop_bridge j y odd).1
  have newodd:shortIter (p%B) x%2=1:=path ▸ (hop_bridge j y odd).2.2.1
  exact Finset.mem_image.mpr ⟨p%B,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ bp),newodd⟩,path⟩

end CollatzLib.CycleShape
