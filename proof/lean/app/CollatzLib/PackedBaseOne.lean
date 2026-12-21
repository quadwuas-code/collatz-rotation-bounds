import CollatzLib.PackedRawClock
namespace CollatzLib.CycleShape.Packed
def SmallOne (U:Nat):Prop:=∀x,0<x → x<U → ∃t,scalarIter t x=1
theorem min_basis:SmallOne 2:=by
  intro x xp small
  have eq:x=1:=by omega
  exact ⟨0,eq⟩

theorem base_step {h t:Nat}(ok:replay h t (seed h h 1)=[])
    (old:SmallOne (2^h)):SmallOne (2^(h+1)):=by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro xp xu
    by_cases low:x<2^h
    · exact old x xp low
    · have floor:2^h≤x:=by omega
      let i:=x-2^h
      have ip:i<2^h:=by dsimp [i];rw [Nat.pow_succ] at xu;omega
      have pos:0<2^h:=Nat.two_pow_pos _
      obtain ⟨s,_,low⟩:=replay_sound h t i _ ok
      rw [unpack_seed ip (by rw [Nat.pow_succ];omega)]
        at low
      change scalarIter s (i+2^h*1)<2^h at low
      rw [Nat.mul_one,show i+2^h=x by dsimp [i];omega] at low
      have drop:scalarIter s x<x:=Nat.lt_of_lt_of_le low floor
      obtain ⟨j,jone⟩:=ih _ drop (iter_pos s x xp) (by omega)
      exact ⟨s+j,by rwa [iter_add]⟩

theorem freeze_small_one {X:Nat}(h:SmallOne X):PureRawBasin X:=by
  intro x xp cut
  obtain ⟨t,last⟩:=h x xp cut
  exact ⟨t+pCount t x,by rwa [raw_clock]⟩
end CollatzLib.CycleShape.Packed
