import CollatzLib.ReducedLanguage
import CollatzLib.CenteredLags
namespace CollatzLib.CycleShape
open Collatz

/-- Equal complete odd-time profiles distinguish one additional binary
digit because both terminal states are odd, even for the empty profile. -/
theorem same_hop_profile_dvd (J x y:ℕ) (ox:x%2=1) (oy:y%2=1) (lt:x<y)
    (eq:∀j≤J,hopTime j x=hopTime j y):2^(hopTime J x+1)∣y-x:=by
  induction J generalizing x y with
  | zero=>
    simp only [hopTime,zero_add,pow_one];omega
  | succ J ih=>
    have e:hopExp x=hopExp y:=by simpa [hopTime] using eq 1 (by omega)
    have u:∀j≤J,hopTime j (hop x)=hopTime j (hop y):=by
      intro j jp;have f:=eq (j+1) (by omega)
      simp only [hopTime,e,Nat.add_right_inj] at f
      exact f
    have fx:=(hop_factor x).1;have fy:=(hop_factor y).1;rw [←e] at fy
    have hi:hop x<hop y:=by
      apply (Nat.mul_lt_mul_left (Nat.two_pow_pos (hopExp x))).mp;omega
    have div:=ih (hop x) (hop y) (hop_factor x).2 (hop_factor y).2 hi u
    obtain ⟨d,dd⟩:=div
    let P:=2^hopExp x
    change 3*x+1=P*hop x at fx;change 3*y+1=P*hop y at fy
    have dif:3*(y-x)=P*(hop y-hop x):=by simp only [Nat.mul_sub];omega
    rw [dd] at dif
    let H:=hopTime J (hop x)
    have v:2^(hopTime (J+1) x+1)∣3*(y-x):=by
      refine ⟨d,?_⟩;rw [dif];simp only [hopTime,Nat.add_assoc,pow_add,P];ring
    have cop:(2^(hopTime (J+1) x+1)).Coprime 3:=(show Nat.Coprime 2 3 by decide).pow_left _
    exact cop.dvd_of_dvd_mul_left v

theorem local_hop_bounds (J x m:ℕ) (floor_:∀i<J,m≤hopIter i x):
    3^J*x≤2^hopTime J x*hopIter J x ∧
      2^hopTime J x*hopIter J x*m^J≤(3*m+1)^J*x:=by
  induction J generalizing x with
  | zero=>simp [hopTime,hopIter]
  | succ J ih=>
    obtain ⟨lo,hi⟩:=ih (hop x) (fun j jp=>floor_ (j+1) (by omega))
    have seed:=floor_ 0 (by omega)
    change m≤x at seed
    have f:=(hop_factor x).1
    have f0:3*x≤2^hopExp x*hop x:=by omega
    have f1:2^hopExp x*hop x*m≤(3*m+1)*x:=by nlinarith only [seed,congrArg (·*m) f]
    have h1:=Nat.mul_le_mul_left (2^hopExp x) lo
    have h2:=Nat.mul_le_mul_left (3^J) f0
    have h3:=Nat.mul_le_mul_left (2^hopExp x*m) hi
    have h4:=Nat.mul_le_mul_left ((3*m+1)^J) f1
    simp only [hopTime,hopIter,pow_succ,pow_add]
    constructor <;> nlinarith only [h1,h2,h3,h4]

private theorem small_tilt {j:ℕ} (t:j≤200):
    1024*(3*131072+1)^j ≤1025*(3*131072)^j:=by
  cases j with
  | zero=>decide
  | succ k=>
    have z:=pow_inc (3*131072) k
    have w:=Nat.mul_le_mul_left 1025 z
    have hh:1025*(k+1)≤3*131072+1:=by omega
    have kbound:=Nat.mul_le_mul_right ((3*131072+1)^k) hh
    rw [pow_succ (3*131072+1) k] at w ⊢
    nlinarith only [w,kbound]

/-- Local tilt over at most 200 odd updates, independent of the total
period or total power gap. -/
theorem local_hop_tilt {j x:ℕ} (small:j≤200) (floor_:∀i<j,131072≤hopIter i x):
    3^j*x≤2^hopTime j x*hopIter j x ∧
    1024*(2^hopTime j x*hopIter j x)≤1025*(3^j*x):=by
  obtain ⟨lo,up⟩:=local_hop_bounds j x 131072 floor_
  have s:=small_tilt small
  have p:=Nat.mul_le_mul_left 1024 up;have q:=Nat.mul_le_mul_right x s
  rw [mul_pow] at q
  refine ⟨lo,(Nat.mul_le_mul_right_iff (Nat.pow_pos (by decide:0<131072) (n:=j))).mp ?_⟩
  nlinarith only [p,q]

def railLo (C D Q k j:ℕ):ℕ:=
  let v:=(3^j*k*D-1)/(C*Q)
  if v=0 then 0 else v.log2+1

def railHi (Q k j:ℕ):ℕ:=((3^j*(k+1)*1025)/(Q*1024)).log2

def railProd (C D Q k J:ℕ):ℕ:=
  ∏j∈Finset.range J, (railHi Q k (j+1)+1-railLo C D Q k (j+1))

theorem rail_membership {S:Finset ℕ} {C D Q k x m j:ℕ} (dp:0<D) (qp:0<Q) (cp:0<C)
    (cl:HopClosed S) (xs:x∈S) (low:131072 ≤ m) (floor_:∀z∈S,m≤z)
    (roof:∀z∈S,D*z≤C*m) (left:k*m≤Q*x) (right:Q*x<(k+1)*m) (small:j≤200):
    hopTime j x∈Finset.Icc (railLo C D Q k j) (railHi Q k j):=by
  have p:=local_hop_tilt small (fun i _=>low.trans (floor_ _ (cl x xs i)))
  let h:=hopTime j x;let y:=hopIter j x
  have f:m≤y:=floor_ _ (cl x xs j)
  have w:D*y≤C*m:=roof _ (cl x xs j)
  change 3^j*x≤2^h*y ∧ 1024*(2^h*y)≤1025*(3^j*x) at p
  have mp:0 < m:=by omega
  have l:3^j*k*D≤2^h*(C*Q):=by
    apply (Nat.mul_le_mul_right_iff mp).mp
    have a:=Nat.mul_le_mul_left (3^j*D) left
    have b:=Nat.mul_le_mul_left (D*Q) p.1
    have c:=Nat.mul_le_mul_left (2^h*Q) w
    nlinarith only [a,b,c]
  have u:2^h*(Q*1024)≤3^j*(k+1)*1025:=by
    apply (Nat.mul_le_mul_right_iff mp).mp
    have a:=Nat.mul_le_mul_left (2^h*Q*1024) f
    have b:=Nat.mul_le_mul_left Q p.2
    have c:=Nat.mul_le_mul_left (3^j*1025) right.le
    nlinarith only [a,b,c]
  apply Finset.mem_Icc.mpr
  constructor
  · unfold railLo
    dsimp only
    split
    · omega
    · rename_i ne
      apply Nat.succ_le_of_lt
      apply (Nat.log2_lt ne).mpr
      apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos cp qp)).mpr
      change 3^j*k*D-1 < 2^h*(C*Q)
      have pos:0<2^h*(C*Q):=Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos cp qp)
      omega
  · have hh:2^h≤(3^j*(k+1)*1025)/(Q*1024):=(Nat.le_div_iff_mul_le (by positivity)).mpr u
    change h≤((3^j*(k+1)*1025)/(Q*1024)).log2
    exact (Nat.le_log2 (lt_of_lt_of_le (Nat.two_pow_pos _) hh).ne').mpr hh

def stripBin (S:Finset ℕ) (m Q k:ℕ):Finset ℕ:=
  S.filter fun x=>k*m≤Q*x ∧ Q*x<(k+1)*m

/-- A bin injects into its finite product of independent cumulative
halving bands; if the same complete profile occurred twice, the final
extra odd bit would already separate the inputs by more than the bin. -/
theorem odd_strip_bin_price {S:Finset ℕ} {C D Q k m t J:ℕ}
    (dp:0<D) (qp:0<Q) (cp:0<C) (cl:HopClosed S) (odd:∀x∈S,x%2=1)
    (low:131072 ≤ m) (floor_:∀z∈S,m≤z) (roof:∀z∈S,D*z≤C*m)
    (bits:m≤Q*2^t) (tm:2≤t) (small:J≤200)
    (reach:2^(t-2)*(C*Q)<3^J*k*D):
    (stripBin S m Q k).card≤railProd C D Q k J:=by
  let P (i:Fin J):=↥(Finset.Icc (railLo C D Q k (i.val+1)) (railHi Q k (i.val+1)))
  let F (x:↥(stripBin S m Q k)):∀i:Fin J,P i:=fun i=>
    ⟨hopTime (i.val+1) x.val,rail_membership dp qp cp cl (Finset.mem_filter.mp x.property).1 low floor_ roof
      (Finset.mem_filter.mp x.property).2.1 (Finset.mem_filter.mp x.property).2.2 (by omega)⟩
  have large (x:↥(stripBin S m Q k)):t≤hopTime J x.val+1:=by
    obtain ⟨mem,l,_⟩:=Finset.mem_filter.mp x.property
    have a:= local_hop_bounds J x.val 0 (fun _ _=>Nat.zero_le _)
    have u:=roof _ (cl _ mem J)
    have mp:0 < m:=by omega
    have b:3^J*k*D≤2^hopTime J x.val*(C*Q):=by
      apply (Nat.mul_le_mul_right_iff mp).mp
      have e:=Nat.mul_le_mul_left (3^J*D) l
      have f:=Nat.mul_le_mul_left (D*Q) a.1
      have g:=Nat.mul_le_mul_left (2^hopTime J x.val*Q) u
      nlinarith only [e,f,g]
    have p:=(Nat.mul_lt_mul_right (Nat.mul_pos cp qp)).mp (reach.trans_le b)
    have v:=(Nat.pow_lt_pow_iff_right (by decide:1<2)).mp p
    omega
  have inj:Function.Injective F:=by
    intro x y w
    have wh(i:ℕ)(le:i≤J):hopTime i x.val=hopTime i y.val:=by
      cases i with
      | zero=>rfl
      | succ k=>exact congrArg Subtype.val (congrFun w (⟨k,by omega⟩:Fin J))
    have xx:=Finset.mem_filter.mp x.property
    have yy:=Finset.mem_filter.mp y.property
    have neq (z z':↥(stripBin S m Q k)) (same:∀i≤J,hopTime i z.val=hopTime i z'.val)
        (lt:z.val<z'.val):False:=by
      have zs:=Finset.mem_filter.mp z.property;have ys:=Finset.mem_filter.mp z'.property
      have d:=same_hop_profile_dvd J z.val z'.val (odd _ zs.1) (odd _ ys.1) lt same
      have md:=Nat.le_of_dvd (Nat.sub_pos_of_lt lt) d
      have large_:=Nat.pow_le_pow_right (by decide:0<2) (large z)
      have sz:=Nat.mul_le_mul_left Q (large_.trans md)
      rw [Nat.mul_sub] at sz
      have lb:=zs.2.1;have ub:=ys.2.2;rw [Nat.add_mul,Nat.one_mul] at ub
      have aa:=Nat.mul_le_mul_left Q lt.le
      omega
    rcases lt_trichotomy x.val y.val with a|e|a
    · exact (neq x y wh a).elim
    · exact Subtype.ext e
    · exact (neq y x (fun i ih=>(wh i ih).symm) a).elim
  have z:=Fintype.card_le_of_injective F inj
  simp only [Fintype.card_coe,Fintype.card_pi,P,Nat.card_Icc] at z
  unfold railProd
  rw [← Fin.prod_univ_eq_prod_range]
  exact z

end CollatzLib.CycleShape

namespace CollatzLib.CycleShape
open Collatz

/-- A fixed cutoff bounds only the LOCAL comparison depth in this
packing computation, not the orbit length or the numbers tested. -/
def stripDepth (C D Q k t:ℕ):ℕ:=
  ((List.range 201).find? fun j=>2^(t-2)*(C*Q)<3^j*k*D).getD 201

def stripPrice (C D Q t:ℕ):ℕ:=
  ∑k∈Finset.Icc Q (C*Q/D),railProd C D Q k (stripDepth C D Q k t)

def stripReady (C D Q t:ℕ):Bool:=
  (List.range (C*Q/D+1-Q)).all fun i=>
    let k:=Q+i;let J:=stripDepth C D Q k t
    decide (J≤200 ∧ 2^(t-2)*(C*Q)<3^J*k*D)

/-- A common low-tilt annulus containing an entire hop-closed collection
can hold only the sum of the exact phase-profile allowances of its bins. -/
theorem odd_strip_packing {S:Finset ℕ} {C D Q m t:ℕ}
    (dp:0<D) (qp:0<Q) (cp:0<C) (cl:HopClosed S) (odd:∀x∈S,x%2=1)
    (low:131072 ≤ m) (floor_:∀z∈S,m≤z) (roof:∀z∈S,D*z≤C*m)
    (bits:m≤Q*2^t) (tm:2≤t) (ready:stripReady C D Q t=true):
    S.card ≤ stripPrice C D Q t:=by
  let bins:=Finset.Icc Q (C*Q/D)
  let f(n:ℕ):=Q*n/m
  have mp:0 < m:=by omega
  have project:∀x∈S,f x∈bins:=by
    intro x xs
    have lo:Q≤f x:=(Nat.le_div_iff_mul_le mp).mpr (by
      simpa only [Nat.mul_comm Q] using Nat.mul_le_mul_left Q (floor_ x xs))
    have up:f x≤C*Q/D:=by
      apply (Nat.le_div_iff_mul_le dp).mpr
      apply (Nat.mul_le_mul_right_iff mp).mp
      have d:=Nat.div_mul_le_self (Q*x) m
      change f x*m≤Q*x at d
      have u:=Nat.mul_le_mul_left Q (roof x xs)
      have e:=Nat.mul_le_mul_left D d
      nlinarith only [e,u]
    exact Finset.mem_Icc.mpr ⟨lo,up⟩
  have same(k:ℕ):(S.filter fun x=>f x=k)=stripBin S m Q k:=by
    ext x;simp only [stripBin,Finset.mem_filter,and_congr_right_iff]
    intro _
    constructor
    · intro e;change Q*x/m=k at e
      have l:=Nat.div_mul_le_self (Q*x) m
      have u:=Nat.lt_mul_div_succ (Q*x) mp
      rw [e] at l u
      exact ⟨l,by simpa only [Nat.mul_comm m] using u⟩
    · rintro ⟨l,u⟩;change Q*x/m=k
      apply Nat.le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul mp).mpr u)
      · exact (Nat.le_div_iff_mul_le mp).mpr l
  have each(k:ℕ)(km:k∈bins):(S.filter (fun x=>f x=k)).card≤railProd C D Q k (stripDepth C D Q k t):=by
    obtain ⟨kl,ku⟩:=Finset.mem_Icc.mp km
    have eq:Q+(k-Q)=k:=by omega
    have j:k-Q∈List.range (C*Q/D+1-Q):=List.mem_range.mpr (by omega)
    have r:=(List.all_eq_true.mp ready) (k-Q) j
    simp only [eq,decide_eq_true_eq] at r
    rw [same]
    exact odd_strip_bin_price dp qp cp cl odd low floor_ roof bits tm r.1 r.2
  exact (Finset.card_eq_sum_card_fiberwise project).trans_le (Finset.sum_le_sum each)

end CollatzLib.CycleShape
