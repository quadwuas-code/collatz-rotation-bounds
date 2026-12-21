import CollatzLib.PackedSeed
namespace CollatzLib.CycleShape.Packed
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

def ReachesBase (U:Nat):Prop:=∀x,0<x → x<U → ∃s,0<scalarIter s x ∧ scalarIter s x<131072
theorem base : ReachesBase 131072:=fun x xp lo=>⟨0,xp,lo⟩
theorem iter_pos (t x:Nat)(xp:0<x):0<scalarIter t x:=by
  induction t generalizing x with
  | zero=>exact xp
  | succ t ih=>
    apply ih;unfold scalarStep;split <;>omega

theorem enlarge {G U:Nat}(old:ReachesBase G)(drop:∀x,G≤x → x<U → ∃t,scalarIter t x<x):
    ReachesBase U:=by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro xp xu
    by_cases base:x<G
    · exact old x xp base
    · obtain ⟨t,lt⟩:=drop x (by omega) xu
      obtain ⟨s,go,low⟩:=ih _ lt (iter_pos t x xp) (by omega)
      exact ⟨t+s,by rwa [iter_add],by rwa [iter_add]⟩

def Dense (d h f k:Nat):Prop:=∀i<k,∃t,replay h t (seed d h (f+i))=[]
theorem Dense.join {d h f a b:Nat}(L:Dense d h f a)(R:Dense d h (f+a) b):Dense d h f (a+b):=by
  intro i bound;by_cases le:i<a
  · exact L i le
  · have z:=R (i-a) (by omega)
    rwa [show f+a+(i-a)=f+i by omega] at z

theorem dense_floor {d h f:Nat}(size:2^d*f=2^h)(L:Dense d h f f)
    (old:ReachesBase (2^h)):ReachesBase (2^(h+1)):=by
  apply enlarge old;intro x floor limit
  let u:=2^d;let g:=x/u;let r:=x%u
  have pos:0<u:=Nat.two_pow_pos _
  have rec_:r+u*g=x:=Nat.mod_add_div x u
  have rp:r<u:=Nat.mod_lt _ pos
  have lower:f≤g:=(Nat.le_div_iff_mul_le pos).mpr
    (by have cut:f*u=2^h:=Nat.mul_comm f u ▸ size;rw [cut];exact floor)
  have cut:(f+f)*u=2^(h+1):=by
    dsimp only [u];rw [Nat.add_mul,show f*2^d=2^h by simpa [Nat.mul_comm] using size,Nat.pow_succ];omega
  have upper:g<f+f:=(Nat.div_lt_iff_lt_mul pos).mpr (by rwa [cut])
  have gp:g<2^(h+1):=by
    have small:=Nat.le_mul_of_pos_left g pos
    omega
  obtain ⟨t,yes⟩:=L (g-f) (by omega)
  rw [show f+(g-f)=g by omega] at yes
  obtain ⟨s,_,lt⟩:=replay_sound h t r _ yes
  rw [unpack_seed rp gp] at lt
  change scalarIter s (r+u*g)<2^h at lt
  rw [rec_] at lt
  exact ⟨s,Nat.lt_of_lt_of_le lt floor⟩

end CollatzLib.CycleShape.Packed
