import CollatzLib.PackedFiniteCycle
import CollatzLib.PackedMixedBase
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

private theorem first_affine (n:Nat):2*scalarStep n=3^pOdd n*n+pOdd n:=by
  by_cases e:n%2=0 <;> simp [pOdd,scalarStep,e] <;> omega

private theorem iter_strict_lower (t n:Nat)(count:0<pCount t n):
    3^pCount t n*n<2^t*scalarIter t n:=by
  induction t generalizing n with
  | zero => cases count
  | succ t ih =>
    let o:=pOdd n;let y:=scalarStep n;let a:=pCount t y
    have ap:0<3^a:=Nat.pow_pos (by decide)
    have bit:2*y=3^o*n+o:=first_affine n
    have eq:3^pCount (t+1) n*n=3^a*(3^o*n):=by
      dsimp only [pCount,a,o,y];rw [Nat.pow_add];ac_rfl
    have en:2^(t+1)*scalarIter (t+1) n=2*(2^t*scalarIter t y):=by
      dsimp only [scalarIter,y];rw [Nat.pow_succ];ac_rfl
    rw [eq,en]
    by_cases op:0<o
    · have b:=Nat.mul_lt_mul_of_pos_left (show 3^o*n<2*y by omega) ap
      have c:=Nat.mul_le_mul_left 2 (scale_lower t y)
      have perm:3^a*(2*y)=2*(3^a*y):=by ac_rfl
      exact Nat.lt_of_lt_of_le b (perm ▸ c)
    · have az:0<a:=by change 0<o+a at count;omega
      have h:=Nat.mul_lt_mul_of_pos_left (ih y az) (by decide:0<2)
      have perm:3^a*(3^o*n)=2*(3^a*y):=by
        have pe:3^o*n=2*y:=by omega
        rw [pe];ac_rfl
      exact perm ▸ h

private theorem all_half (t n:Nat)(c:pCount t n=0):n=2^t*scalarIter t n:=by
  induction t generalizing n with
  | zero=>simp [scalarIter]
  | succ t ih=>
    have one:=first_affine n
    have o:pOdd n=0:=by simp only [pCount] at c;omega
    have r:pCount t (scalarStep n)=0:=by simp [pCount,o] at c;exact c
    have back:=ih _ r
    rw [o] at one
    simp only [Nat.pow_zero,Nat.one_mul,Nat.add_zero] at one
    rw [Nat.pow_succ]
    change n=2^t*2*scalarIter t (scalarStep n)
    grind

theorem true_short_gap {B m:Nat}(bp:0<B)(mp:0<m)(ret:scalarIter B m=m):
    0<pCount B m ∧ 3^pCount B m<2^B:=by
  have count:0<pCount B m:=by
    by_cases c:pCount B m=0
    · have z:=all_half B m c
      rw [ret] at z
      have e:1<2^B:=by
        cases B with
        | zero=>omega
        | succ t=>rw [Nat.pow_succ];have u:=Nat.two_pow_pos t;omega
      have q:=Nat.mul_lt_mul_of_pos_right e mp
      omega
    · omega
  have b:=iter_strict_lower B m count
  rw [ret] at b
  exact ⟨count,Nat.lt_of_mul_lt_mul_right b⟩

theorem short_upper_scale (B n m:Nat)(bottom:∀j<B,m≤scalarIter j n):
    2^B*m^pCount B n*scalarIter B n≤(3*m+1)^pCount B n*n:=by
  induction B generalizing n with
  | zero=>simp [pCount,scalarIter]
  | succ B ih=>
    let o:=pOdd n;let y:=scalarStep n;let a:=pCount B y
    have q:2^B*m^a*scalarIter B y≤(3*m+1)^a*y:=
      ih y (fun j jb=>by exact bottom (j+1) (by omega))
    have bit:2*y=3^o*n+o:=first_affine n
    have lo:m≤n:=bottom 0 (by omega)
    have ok:2*m^o*y≤(3*m+1)^o*n:=by
      by_cases e:n%2=0
      · have z:o=0:=by simp [o,pOdd,e]
        rw [z] at bit ⊢;simp at bit ⊢;omega
      · have z:o=1:=by simp [o,pOdd,e]
        rw [z] at bit ⊢;simp only [Nat.pow_one] at bit ⊢
        calc
          2*m*y=m*(2*y):=by ac_rfl
          _=m*(3*n+1):=congrArg (m*·) bit
          _=3*m*n+m:=by simp only [Nat.mul_add,Nat.mul_one];ac_rfl
          _≤3*m*n+n:=Nat.add_le_add_left lo _
          _=(3*m+1)*n:=by simp [Nat.add_mul]
    have lift:=Nat.mul_le_mul_left (2*m^o) q
    have up:=Nat.mul_le_mul_left ((3*m+1)^a) ok
    have one:2^(B+1)*m^pCount (B+1) n*scalarIter (B+1) n=
        (2*m^o)*(2^B*m^a*scalarIter B y):=by
      dsimp only [pCount,scalarIter,o,a,y];rw [Nat.pow_add m,Nat.pow_succ 2 B];ac_rfl
    have two:(3*m+1)^pCount (B+1) n*n=
        (3*m+1)^a*((3*m+1)^o*n):=by
      dsimp only [pCount,o,a,y];rw [Nat.pow_add];ac_rfl
    rw [one,two]
    have more:(2*m^o)*((3*m+1)^a*y)=(3*m+1)^a*(2*m^o*y):=by ac_rfl
    exact Nat.le_trans lift (more ▸ up)

private theorem pow_swap (x y z:Nat):(x^y)^z=(x^z)^y:=by rw [←Nat.pow_mul,Nat.mul_comm y z,Nat.pow_mul]

/-- Exact natural-number Farey test, with no logarithm or floating point. -/
theorem plain_farey_gate {B x G p q u v:Nat}(xp:0<x)(bp:0<B)(ret:scalarIter B x=x)
    (min_:∀i<B,x≤scalarIter i x)(floor:G≤x)
    (qp:0<q)(lo:2^p≤3^q)(hi:(3*G+1)^v<2^u*G^v)(det:u*q=p*v+1):
    q+v≤pCount B x:=by
  let a:=pCount B x
  obtain ⟨ap,gap⟩:=true_short_gap bp xp ret
  change 0<a at ap
  change 3^a<2^B at gap
  have g:=short_upper_scale B x G (fun i h=>Nat.le_trans floor (min_ i h))
  rw [ret] at g
  have up:2^B*G^a≤(3*G+1)^a:=(Nat.mul_le_mul_right_iff xp).mp g
  have below:p*a<q*B:=by
    by_cases no:q*B≤p*a
    · have r:(3^q)^a<2^(q*B):=by
        rw [Nat.mul_comm q B,Nat.pow_mul,pow_swap 3 q a]
        exact Nat.pow_lt_pow_left gap (by omega:q≠0)
      have s:2^(p*a)≤(3^q)^a:=by
        rw [Nat.pow_mul]
        exact Nat.pow_le_pow_left lo a
      have t:=Nat.pow_le_pow_right (by decide:0<2) no
      exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans t s)) r)
    · omega
  have above:v*B<u*a:=by
    by_cases no:u*a≤v*B
    · have s:=Nat.pow_le_pow_left up v
      have g:=Nat.pow_lt_pow_left hi (by omega:a≠0)
      rw [Nat.mul_pow,pow_swap G a v,pow_swap (3*G+1) a v] at s
      rw [Nat.mul_pow] at g
      have f:=Nat.lt_of_le_of_lt s g
      have z: (2^B)^v<(2^u)^a:=Nat.lt_of_mul_lt_mul_right f
      rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm B v] at z
      exact False.elim ((Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide:0<2) no)) z)
    · omega
  have aa:=Nat.mul_le_mul_left v (Nat.succ_le_of_lt below)
  have bb:=Nat.mul_le_mul_left q (Nat.succ_le_of_lt above)
  have dd:=congrArg (fun j=>j*a) det
  have nn:v*(p*a+1)+q*(v*B+1)≤v*(q*B)+q*(u*a):=Nat.add_le_add aa bb
  let Z:=(p*v)*a+(q*v)*B
  have left:v*(p*a+1)+q*(v*B+1)=Z+(q+v):=by
    rw [Nat.mul_add v,Nat.mul_add q,Nat.mul_one,Nat.mul_one]
    dsimp only [Z];ac_rfl
  have right:v*(q*B)+q*(u*a)=Z+a:=by
    calc
      _=(q*v)*B+(u*q)*a:=by ac_rfl
      _=_:=by rw [dd,Nat.add_mul,Nat.one_mul];dsimp only [Z];ac_rfl
  rw [left,right] at nn
  change q+v≤a
  omega
end CollatzLib.CycleShape.Packed
