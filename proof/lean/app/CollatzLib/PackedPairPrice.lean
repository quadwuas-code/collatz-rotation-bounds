import CollatzLib.PackedFareyCore
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

private def Price (m t x:Nat):Prop:=
    (2^t*scalarIter t x)^2*m^pCount t x≤(9*m+5)^pCount t x*x^2

private theorem count_chunks (s t n:Nat):
    pCount (s+t) n=pCount s n+pCount t (scalarIter s n):=by
  induction s generalizing n with
  | zero=>simp [pCount,scalarIter]
  | succ s ih =>
    rw [Nat.succ_add]
    simp only [pCount,scalarIter,ih,Nat.add_assoc]

private theorem join {m s t n:Nat}(early:Price m s n)(late:Price m t (scalarIter s n)):
    Price m (s+t) n:=by
  let y:=scalarIter s n;let z:=scalarIter t y
  let a:=pCount s n;let b:=pCount t y
  change (2^s*y)^2*m^a≤(9*m+5)^a*n^2 at early
  change (2^t*z)^2*m^b≤(9*m+5)^b*y^2 at late
  unfold Price
  rw [iter_add,count_chunks]
  change (2^(s+t)*z)^2*m^(a+b)≤(9*m+5)^(a+b)*n^2
  calc
    _=((2^s)^2*m^a)*((2^t*z)^2*m^b):=by
      simp only [Nat.pow_add,Nat.mul_pow];ac_rfl
    _≤((2^s)^2*m^a)*((9*m+5)^b*y^2):=Nat.mul_le_mul_left _ late
    _=(9*m+5)^b*((2^s*y)^2*m^a):=by rw [Nat.mul_pow];ac_rfl
    _≤(9*m+5)^b*((9*m+5)^a*n^2):=Nat.mul_le_mul_left _ early
    _=_:=by rw [Nat.pow_add];ac_rfl

private theorem even_one {m n:Nat}(e:n%2=0):Price m 1 n:=by
  have eq:2*scalarStep n=n:=by simp [scalarStep,e];omega
  unfold Price
  simp only [Nat.pow_one,pCount,scalarIter,pOdd,e,if_true,Nat.add_zero,Nat.zero_add,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
  rw [eq];exact Nat.le_refl _

private theorem high_square {m n:Nat}(np:5≤n)(high:4*m≤3*n+1):
    (3*n+1)^2*m≤(9*m+5)*n^2:=by
  have e:(3*n+1)*(6*n+1)≤4*(5*n^2):=by
    obtain ⟨r,e⟩:∃r,n=r+5:=⟨n-5,by omega⟩
    rw [e]
    grind
  have u:=Nat.mul_le_mul_right (6*n+1) high
  have c:4*(m*(6*n+1))≤4*(5*n^2):=by
    rw [←Nat.mul_assoc]
    exact Nat.le_trans u e
  have w: m*(6*n+1)≤5*n^2:=(Nat.mul_le_mul_left_iff (by decide:0<4)).mp c
  have l:(3*n+1)^2*m=(9*m)*n^2+m*(6*n+1):=by grind
  rw [l,Nat.add_mul]
  exact Nat.add_le_add_left w _

private theorem high_one {m n:Nat}(mp:5≤m)(floor:m≤n)(o:n%2≠0)(high:4*m≤3*n+1):
    Price m 1 n:=by
  have eq:2*scalarStep n=3*n+1:=by simp [scalarStep,o];omega
  change (2^1*scalarStep n)^2*m^(pOdd n+0)≤(9*m+5)^(pOdd n+0)*n^2
  rw [Nat.pow_one 2,eq,show pOdd n=1 by simp [pOdd,o]]
  simpa using high_square (Nat.le_trans mp floor) high

private theorem odd_pair {m n:Nat}(floor:m≤n)(o:n%2≠0)(next:(scalarStep n)%2≠0):
    Price m 2 n:=by
  have x:2*scalarStep n=3*n+1:=by simp [scalarStep,o];omega
  have y:2*scalarStep (scalarStep n)=3*(scalarStep n)+1:=by rw [scalarStep,if_neg next];omega
  have z:4*scalarIter 2 n=9*n+5:=by
    change 4*scalarStep (scalarStep n)=9*n+5
    omega
  have b:(4*scalarIter 2 n)*m≤(9*m+5)*n:=by
    rw [z,Nat.add_mul,Nat.add_mul]
    have e:(9*n)*m=(9*m)*n:=by ac_rfl
    rw [e];exact Nat.add_le_add_left (Nat.mul_le_mul_left 5 floor) _
  have two:pCount 2 n=2:=by simp [pCount,pOdd,o,next]
  unfold Price
  rw [two,show (2:Nat)^2=4 by decide,←Nat.mul_pow,←Nat.mul_pow]
  exact Nat.pow_le_pow_left b 2

private theorem path_price (m t n:Nat)(m5:5≤m)
    (end_:scalarIter t n=m)(floor:∀i≤t,m≤scalarIter i n):Price m t n:=by
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih=>
    by_cases zero:t=0
    · subst t;simp [Price,pCount,scalarIter]
    have ext (u:Nat)(up:0<u)(ut:u≤t)(pref:Price m u n):Price m t n:=by
      let s:=t-u
      have eq:u+s=t:=Nat.add_sub_of_le ut
      have ep:scalarIter s (scalarIter u n)=m:=by rwa [←iter_add,eq]
      have fl (j:Nat) (jb:j≤s):m≤scalarIter j (scalarIter u n):=by
        rw [←iter_add]
        exact floor (u+j) (by omega)
      have bound:=join pref (ih s (by omega) (scalarIter u n) ep fl)
      rwa [eq] at bound
    have base:m≤n:=floor 0 (Nat.zero_le _)
    by_cases e:n%2=0
    · exact ext 1 (by decide) (by omega) (even_one e)
    by_cases high:4*m≤3*n+1
    · exact ext 1 (by decide) (by omega) (high_one m5 base e high)
    have NE:2*scalarStep n=3*n+1:=by simp [scalarStep,e];omega
    have nt:2≤t:=by
      by_cases one:t=1
      · rw [one] at end_
        change scalarStep n=m at end_
        rw [end_] at NE
        omega
      · omega
    have next:(scalarStep n)%2≠0:=by
      intro ce
      have at2:=floor 2 nt
      change m≤scalarStep (scalarStep n) at at2
      rw [scalarStep,if_pos ce] at at2
      omega
    exact ext 2 (by decide) nt (odd_pair base e next)

/-- Paired odd steps at any low vertex give the exact universal
scale-tightening 2^(2*b) m^a ≤ (9m+5)^a. A single high odd
step pays its own bound; the low steps use disjoint adjacent pairs. -/
theorem pair_clock {B m:Nat}(m5:5≤m)(closed:scalarIter B m=m)
    (bottom:∀j<B,m≤scalarIter j m):
    2^(2*B)*m^pCount B m≤(9*m+5)^pCount B m:=by
  have e (j:Nat)(hl:j≤B):m≤scalarIter j m:=by
    by_cases same:j=B
    · rw [same,closed]
      exact Nat.le_refl _
    · exact bottom j (by omega)
  have h:=path_price m B m m5 closed e
  unfold Price at h
  rw [closed,Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm B 2] at h
  have perm:(2^(2*B)*m^2)*m^pCount B m=(2^(2*B)*m^pCount B m)*m^2:=by ac_rfl
  rw [perm] at h
  exact (Nat.mul_le_mul_right_iff (Nat.pow_pos (by omega:0<m))).mp h
end CollatzLib.CycleShape.Packed
