import CollatzLib.PackedBasin
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

def pOdd(n:Nat):Nat:=if n%2=0 then 0 else 1
def pCount:Nat → Nat → Nat
  | 0,_=>0
  | t+1,n=>pOdd n+pCount t (scalarStep n)
private theorem pstep_shift (n k : Nat) :
    pOdd (n+2*k)=pOdd n ∧
      scalarStep (n+2*k)=scalarStep n+3^(pOdd n)*k := by
  by_cases e : n%2=0
  · simp [pOdd,scalarStep,Nat.add_mod,e];omega
  · have o:n%2=1 := by omega
    simp [pOdd,scalarStep,Nat.add_mod,o];omega

theorem pure_shift (t n k : Nat) :
    pCount t (n+2^t*k)=pCount t n ∧
    scalarIter t (n+2^t*k)=scalarIter t n+3^(pCount t n)*k := by
  induction t generalizing n k with
  | zero => simp [pCount,scalarIter]
  | succ t ih =>
    have ex : 2^(t+1)*k=2*(2^t*k) := by rw [Nat.pow_succ];grind
    have ⟨o,s⟩:=pstep_shift n (2^t*k)
    have h:=ih (scalarStep n) (3^pOdd n*k)
    have re : 3^pOdd n*(2^t*k)=2^t*(3^pOdd n*k) := by ac_rfl
    rw [ex];simp only [pCount,scalarIter,o,s,re,h.1,h.2,Nat.pow_add]
    grind

def hard8 : List Nat := [27,31,47,63,71,91,103,111,127,155,159,167,191,207,223,231,239,251,255]

private theorem low_prefix : ∀r:Fin 256,r.val∈hard8 ∨ ∃t:Fin 9,
    scalarIter t (131072+r.val)<131072+r.val ∧ 3^pCount t (131072+r.val)≤2^t.val:=by decide

/-- Every residue not in hard8 has a genuine lower iterate, at all heights
above 2^17, rather than only at the closed numerical representatives. -/
theorem drop_or_hard {x:Nat}(floor:131072≤x):x%256∈hard8 ∨ ∃t,scalarIter t x<x:=by
  let r:=x%256;let quo:=x/256
  have lt:r<256:=Nat.mod_lt _ (by decide)
  obtain h|⟨t,drop,coef⟩:=low_prefix ⟨r,lt⟩
  · exact Or.inl h
  right
  have fq:512≤quo:=by dsimp [quo];omega
  let v:=quo-512
  have d:x=131072+r+256*v:=by
    have e:=Nat.mod_add_div x 256
    dsimp only [v,quo,r] at *;omega
  have tl:t.val≤8:=by omega
  have e:2^t.val*2^(8-t.val)=256:=by rw [←Nat.pow_add,Nat.add_sub_of_le tl]
  let z:=2^(8-t.val)*v
  have ds:131072+r+2^t.val*z=x:=by dsimp only [z];rw [←Nat.mul_assoc,e];exact d.symm
  have ex:=(pure_shift t (131072+r) z).2
  rw [ds] at ex
  have inc:=Nat.mul_le_mul_right z coef
  change scalarIter t.val (131072+r)<131072+r at drop
  have less:scalarIter t x<x:=by
    rw [ex,←ds]
    exact Nat.add_lt_add_of_lt_of_le drop inc
  exact ⟨_,less⟩

def Sparse (d h f k:Nat):Prop:=∀i<k,∀r∈hard8,∃t,replay h t (stripe d h (f+i) r)=[]
theorem Sparse.join {d h f a b:Nat}(L:Sparse d h f a)(R:Sparse d h (f+a) b):Sparse d h f (a+b):=by
  intro i bound;by_cases le:i<a
  · exact L i le
  · have z:=R (i-a) (by omega)
    rwa [show f+a+(i-a)=f+i by omega] at z

theorem sparse_floor {d h f:Nat}(size:256*2^d*f=2^h)(high:131072≤2^h)
    (batch:Sparse d h f f)(old:ReachesBase (2^h)):ReachesBase (2^(h+1)):=by
  apply enlarge old;intro x lo hi
  obtain hard|drop:=drop_or_hard (Nat.le_trans high lo)
  · let a:=x/256;let b:=a/2^d;let i:=a%2^d;let r:=x%256
    have ip:i<2^d:=Nat.mod_lt _ (Nat.two_pow_pos _)
    have rp:r<256:=Nat.mod_lt _ (by decide)
    have decomp:r+256*(i+2^d*b)=x:=by
      dsimp only [r,i,b];rw [Nat.mod_add_div];exact Nat.mod_add_div x 256
    have q:256*2^d*b≤x:=by
      rw [←decomp]
      simp only [Nat.mul_add,Nat.mul_assoc]
      omega
    have up:0<256*2^d:=Nat.mul_pos (by decide) (Nat.two_pow_pos _)
    have bb:b<f+f:=by
      apply (Nat.mul_lt_mul_left up).mp
      rw [Nat.mul_add,size]
      rw [Nat.pow_succ] at hi
      omega
    have beyond:x<256*2^d*(b+1):=by
      have z:=Nat.mul_le_mul_left 256 (Nat.succ_le_of_lt ip)
      rw [Nat.mul_succ] at z
      rw [←decomp]
      simp only [Nat.mul_add,Nat.mul_succ,Nat.mul_assoc]
      omega
    have bf:f≤b:=by
      by_cases no:b<f
      · have u:256*2^d*(b+1)≤256*2^d*f:=Nat.mul_le_mul_left _ (Nat.succ_le_of_lt no)
        rw [size] at u
        exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans u lo)) beyond)
      · omega
    obtain ⟨t,ok⟩:=batch (b-f) (by omega) r hard
    rw [show f+(b-f)=b by omega] at ok
    have bh:b<2^(h+1):=by
      have v:=Nat.le_mul_of_pos_left b up;omega
    obtain ⟨s,_,less⟩:=replay_sound h t i _ ok
    rw [unpack_stripe ip bh rp,decomp] at less
    exact ⟨s,Nat.lt_of_lt_of_le less lo⟩
  · exact drop

end CollatzLib.CycleShape.Packed
