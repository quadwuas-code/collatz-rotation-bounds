import CollatzLib.PackedCover
namespace CollatzLib.CycleShape.Packed
private theorem step_cut (n u:Nat):
    scalarStep n<3^pOdd n*u ↔ n<2*u:=by
  by_cases e:n%2=0
  · simp [scalarStep,pOdd,e];omega
  · simp [scalarStep,pOdd,e];omega

/-- Exact binary-to-ternary transport of every integer threshold. -/
theorem scale_cut (t n u:Nat):
    scalarIter t n<3^pCount t n*u ↔ n<2^t*u:=by
  induction t generalizing n u with
  | zero=>simp [scalarIter,pCount]
  | succ t ih=>
    let w:=3^pOdd n
    calc
      _ ↔ scalarStep n<2^t*(w*u):=by
        simpa only [w,scalarIter,pCount,Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]
          using ih (scalarStep n) (w*u)
      _ ↔ n<2*(2^t*u):=by
        simpa only [w,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using step_cut n (2^t*u)
      _ ↔ _:=by rw [Nat.pow_succ];simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

private theorem step_lower (n:Nat):3^pOdd n*n≤2*scalarStep n:=by
  by_cases e:n%2=0 <;> simp [scalarStep,pOdd,e] <;>omega
theorem scale_lower (t n:Nat):3^pCount t n*n≤2^t*scalarIter t n:=by
  induction t generalizing n with
  | zero=>simp [pCount,scalarIter]
  | succ t ih=>
    let w:=3^pOdd n;let y:=scalarStep n;let A:=3^pCount t y
    calc
      3^pCount (t+1) n*n=A*(w*n):=by dsimp only [pCount,A,w,y];rw [Nat.pow_add];ac_rfl
      _≤A*(2*y):=Nat.mul_le_mul_left _ (step_lower n)
      _=2*(A*y):=by ac_rfl
      _≤2*(2^t*scalarIter t y):=Nat.mul_le_mul_left _ (ih y)
      _=2^(t+1)*scalarIter (t+1) n:=by rw [Nat.pow_succ];change _= _*scalarIter t y;ac_rfl

/-- No heuristic coupling of bits and trits: the coarse quotients match
integer-for-integer, for all starts, times, and odd counts. -/
theorem exact_quotient (t n:Nat):scalarIter t n/3^pCount t n=n/2^t:=by
  have dp:0<2^t:=Nat.two_pow_pos _
  have ep:0<3^pCount t n:=Nat.pow_pos (by decide)
  let x:=scalarIter t n/3^pCount t n;let y:=n/2^t
  have a(u:Nat):x<u ↔ y<u:=by
    dsimp only [x,y]
    rw [Nat.div_lt_iff_lt_mul ep,Nat.div_lt_iff_lt_mul dp]
    simpa only [Nat.mul_comm] using scale_cut t n u
  by_cases xy:x≤y
  · have b: y<x+1:=(a _).mp (Nat.lt_succ_self _)
    omega
  · have b: x<y+1:=(a _).mpr (Nat.lt_succ_self _)
    omega

private theorem p_zero (t:Nat):scalarIter t 0=0:=by
  induction t with
  | zero=>rfl
  | succ t ih=>simpa [scalarIter,scalarStep] using ih

/-- A positive right endpoint with residue one modulo the full ternary
multiplier is never reached from below; for nonzero time and a right
endpoint above one the left endpoint is strictly higher. -/
theorem one_residue_preimage {t y x k:Nat}(end_:scalarIter t y=x)
    (anchor:x=1+3^pCount t y*k):x≤y ∧ (0<t → 1<x → x<y):=by
  let D:=2^t;let E:=3^pCount t y;let r:=y%D;let q:=y/D
  have dp:0<D:=Nat.two_pow_pos _
  have rp:r<D:=Nat.mod_lt _ dp
  have hd:r+2^t*q=y:=Nat.mod_add_div y D
  have lift:=pure_shift t r q
  rw [hd] at lift
  have z:scalarIter t r<E:=by
    have v:=(scale_cut t r 1).mpr (by simpa using rp)
    simpa [E,lift.1] using v
  have sum:x=scalarIter t r+E*q:=by
    rw [←end_,lift.2];simp only [E,lift.1]
  change x=1+E*k at anchor
  have ep:0<E:=Nat.pow_pos (by decide)
  by_cases e:E=1
  · have rt:scalarIter t r=0:=by omega
    have rz:r=0:=by
      by_cases good:0<r
      · have no:=iter_pos t r good;omega
      · omega
    rw [e,rt] at sum;simp only [Nat.zero_add,Nat.one_mul] at sum
    have g:=Nat.le_mul_of_pos_left q dp
    change r+D*q=y at hd
    constructor
    · omega
    · intro tp xp
      have dmore:1<D:=by
        cases t with
        | zero=>omega
        | succ t=>dsimp [D];rw [Nat.pow_succ];have z:=Nat.two_pow_pos t;omega
      have qq:0<q:=by omega
      have more:=Nat.mul_lt_mul_of_pos_right dmore qq
      simp only [Nat.one_mul] at more
      omega
  · have mod1:x%E=1:=by rw [anchor,Nat.add_comm (1:Nat),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    have modr:x%E=scalarIter t r:=by
      rw [sum,Nat.add_comm (scalarIter t r),Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt z]
    have rt:scalarIter t r=1:=by omega
    have rz:0<r:=by
      by_cases rr:r=0
      · rw [rr,p_zero] at rt;omega
      · omega
    have v:=scale_lower t r
    rw [rt,Nat.mul_one,←lift.1] at v
    have small:E≤D:=Nat.le_trans (Nat.le_mul_of_pos_right E rz) v
    have mul:=Nat.mul_le_mul_right q small
    rw [rt] at sum
    change r+D*q=y at hd
    constructor
    · omega
    · intro tp xp
      have de:D%2=0:=by
        cases t with
        | zero=>omega
        | succ t=>simp [D,Nat.pow_succ,Nat.mul_mod]
      have three(s:Nat):3^s%2=1:=by
        induction s with
        | zero=>decide
        | succ s ih=>rw [Nat.pow_succ,Nat.mul_mod,ih]
      have es:E%2=1:=three _
      have different:D≠E:=by intro eq;rw [eq,es] at de;omega
      have qq:0<q:=by by_cases qz:q=0 <;> simp_all <;> omega
      have more:=Nat.mul_lt_mul_of_pos_right (show E<D by omega) qq
      omega

theorem closed_avoids_one_residue {t x:Nat}(tp:0<t)(xp:1<x)(closed:scalarIter t x=x):
    ∀k,x≠1+3^pCount t x*k:=by
  intro k eq
  exact (Nat.lt_irrefl x) ((one_residue_preimage closed eq).2 tp xp)
end CollatzLib.CycleShape.Packed
