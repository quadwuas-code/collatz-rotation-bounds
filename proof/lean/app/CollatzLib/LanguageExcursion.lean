import CollatzLib.PeriodicPacking
import CollatzLib.RotationSwap

namespace CollatzLib.CycleShape
open Collatz

/-- Consecutive shortcut parities; one digit per halving, not one digit per raw step. -/
def windowWord : ℕ → ℕ → List ℕ
  | 0, _ => []
  | t+1, x => shortOdd x :: windowWord t (shortStep x)

theorem short_factor_one (x:ℕ):
    2*shortStep x = 3^shortOdd x*x+shortOdd x:=by
  by_cases e:x%2=0
  · simp [shortStep,shortOdd,e];omega
  · simp [shortStep,shortOdd,e];omega

private theorem step_plus (x z:ℕ):
    shortOdd (x+2*z)=shortOdd x ∧
      shortStep (x+2*z)=shortStep x+3^shortOdd x*z:=by
  by_cases e:x%2=0
  · simp [shortStep,shortOdd,Nat.add_mod,e];omega
  · have ox:x%2=1:=by omega
    simp [shortStep,shortOdd,Nat.add_mod,e,ox];omega

private theorem word_add_even (t x k:ℕ):windowWord t (x+2^t*k)=windowWord t x:=by
  induction t generalizing x k with
  | zero=>rfl
  | succ t ih=>
    have eq:2^(t+1)*k=2*(2^t*k):=by rw [pow_succ];ring
    have v:=step_plus x (2^t*k)
    simp only [windowWord,eq,v.1,v.2,List.cons.injEq,true_and]
    rw [show 3^shortOdd x*(2^t*k)=2^t*(3^shortOdd x*k) by ring,ih]

private theorem word_recover_gap (t x d:ℕ)
    (w:windowWord t (x+d)=windowWord t x):2^t∣d:=by
  induction t generalizing x d with
  | zero=>simp
  | succ t ih=>
    obtain ⟨hd,tl⟩:=List.cons.inj w
    have de:2∣d:=by
      by_contra no
      have dm:d%2=1:=by omega
      have m:=Nat.add_mod x d 2
      by_cases even:x%2=0
      · simp [shortOdd,even,dm,Nat.add_mod] at hd
      · have o:x%2=1:=by omega
        simp [shortOdd,o,dm,Nat.add_mod] at hd
    obtain ⟨z,rfl⟩:=de
    rw [(step_plus x z).2] at tl
    have dv:=ih _ _ tl
    have cop:(2^t).Coprime (3^shortOdd x):=
      ((by decide:Nat.Coprime 2 3).pow_left _).pow_right _
    obtain ⟨k,h⟩:=cop.dvd_of_dvd_mul_left dv
    refine ⟨k,?_⟩;rw [h,pow_succ];ring

/-- A factor has exactly one input residue class; it is not an independent
or heuristic random label. -/
theorem windowWord_eq_iff (t x y:ℕ):
    windowWord t x=windowWord t y ↔ x≡y [MOD 2^t]:=by
  wlog le:x≤y generalizing x y
  · exact eq_comm.trans ((this y x (by omega)).trans ⟨fun v=>v.symm,fun v=>v.symm⟩)
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le le
  constructor
  · intro w
    obtain ⟨k,h⟩:=word_recover_gap t x d w.symm
    rw [h];simp [Nat.ModEq,Nat.add_mod]
  · intro m
    have dvd:2^t∣d:=by
      have :=(Nat.modEq_iff_dvd' (show x≤x+d by omega)).mp m
      simpa using this
    obtain ⟨k,rfl⟩:=dvd
    exact (word_add_even t x k).symm

def cycleLanguage (B t x:ℕ):Finset (List ℕ):=
  (Finset.range B).image fun i=>windowWord t (shortIter i x)

private theorem short_cycle_rotation {B x:ℕ} (ret:shortIter B x=x) (i:ℕ):
    shortIter B (shortIter i x)=shortIter i x ∧ shortCount B (shortIter i x)=shortCount B x:=by
  have h:shortIter (B+i) x=shortIter (i+B) x:=by rw [Nat.add_comm]
  have c:shortCount (B+i) x=shortCount (i+B) x:=by rw [Nat.add_comm]
  rw [(short_add B i x).1,(short_add i B x).1,ret] at h
  rw [(short_add B i x).2,(short_add i B x).2,ret] at c
  exact ⟨h.symm,by omega⟩

theorem phase_inj {B x i j:ℕ} (ret:shortIter B x=x)
    (first:∀s,0<s → s<B → shortIter s x≠x) (ib:i<B) (jb:j<B)
    (same:shortIter i x=shortIter j x):i=j:=by
  wlog le:i≤j generalizing i j
  · exact (this jb ib same.symm (by omega)).symm
  by_contra ne
  have p:ShortPeriodic x:=⟨B,by omega,ret⟩
  have pj:ShortPeriodic (shortIter (j-i) x):=⟨B,by omega,(short_cycle_rotation ret _).1⟩
  have v:=short_inj_periodic i p pj (by simpa only [←(short_add (j-i) i x).1,Nat.sub_add_cancel le] using same)
  exact first (j-i) (by omega) (by omega) v.symm

/-- Finite words measure real spatial separation on any integral cycle:
within an absolute height budget each word has only this many available
integer lifts. -/
theorem window_packing {B x M:ℕ} (ret:shortIter B x=x)
    (first:∀s,0<s → s<B → shortIter s x≠x)
    (top:∀i<B,shortIter i x≤M) (t:ℕ):
    B≤(cycleLanguage B t x).card*(M/2^t+1):=by
  let F (i:Fin B) : ↥(cycleLanguage B t x) × Fin (M/2^t+1):=
    (⟨_,Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩⟩,
     ⟨shortIter i.val x/2^t,by exact Nat.lt_succ_of_le (Nat.div_le_div_right (top i.val i.isLt))⟩)
  have inj:Function.Injective F:=by
    intro i j h
    have w:=congrArg (fun z:↥(cycleLanguage B t x) × Fin (M/2^t+1)=>z.1.val) h
    have q:=congrArg (fun z:↥(cycleLanguage B t x) × Fin (M/2^t+1)=>z.2.val) h
    change windowWord t (shortIter i.val x)=windowWord t (shortIter j.val x) at w
    change shortIter i.val x/2^t=shortIter j.val x/2^t at q
    have m:=(windowWord_eq_iff ..).mp w
    change shortIter i.val x%2^t=shortIter j.val x%2^t at m
    have u:=Nat.mod_add_div (shortIter i.val x) (2^t)
    have v:=Nat.mod_add_div (shortIter j.val x) (2^t)
    rw [m,q] at u
    exact Fin.ext (phase_inj ret first i.isLt j.isLt (u.symm.trans v))
  have c:=Fintype.card_le_of_injective F inj
  simpa using c

/-- Upper bound on all pure multipliers of shortcut subblocks of length
at most B. Its size measures actual word excursions, not orbit height. -/
def WordExcursionAtMost (B x K:ℕ):Prop:=
  ∀i t, t≤B → 3^shortCount t (shortIter i x)≤K*2^t

private theorem short_affine_budget (t x K:ℕ)
    (cap:∀i j,i+j≤t → 3^shortCount j (shortIter i x)≤K*2^j):
    2^(t+1)*shortIter t x ≤ 2*3^shortCount t x*x+K*shortCount t x*2^t:=by
  induction t generalizing x with
  | zero=>simp [shortIter,shortCount]
  | succ t ih=>
    let y:=shortStep x
    let o:=shortOdd x
    let c:=shortCount t y
    have cp:∀i j,i+j≤t → 3^shortCount j (shortIter i y)≤K*2^j:=by
      intro i j ij
      exact cap (i+1) j (by omega)
    have h:=ih y cp
    have m:=cap 1 t (by omega)
    change 3^c≤K*2^t at m
    have mult:=Nat.mul_le_mul_left o m
    have eq:2*y=3^o*x+o:=short_factor_one x
    change 2^((t+1)+1)*shortIter t y≤2*3^(o+c)*x+K*(o+c)*2^(t+1)
    change 2^(t+1)*shortIter t y≤2*3^c*y+K*c*2^t at h
    have eq':3^c*(2*y)=3^c*(3^o*x+o):=congrArg (3^c*·) eq
    rw [pow_succ (2:ℕ) (t+1),pow_succ (2:ℕ) t,pow_add]
    rw [pow_succ] at h
    nlinarith only [h,eq',mult]

/-- Long cyclic words with a sparse factor language must pay either an
exceptionally small power gap or a large multiplicative excursion in a
proper block. This excludes full families of row/word combinations, not
just starts below a numerical bound. -/
theorem language_excursion_price {B x K:ℕ} (ret:shortIter B x=x)
    (first:∀s,0<s → s<B → shortIter s x≠x)
    (cap:WordExcursionAtMost B x K) (gap:3^shortCount B x<2^B) (t:ℕ):
    let p:=(cycleLanguage B t x).card
    (B-p)*2^(t+1)*(2^B-3^shortCount B x) ≤ p*(K*shortCount B x*2^B):=by
  let G:=2^B-3^shortCount B x
  let T:=K*shortCount B x*2^B
  have gp:0<G:=Nat.sub_pos_of_lt gap
  have upper(i:ℕ):2*G*shortIter i x≤T:=by
    have v:=short_affine_budget B (shortIter i x) K (by
      intro j k jk
      rw [←(short_add i j x).1]
      exact cap (i+j) k (by omega))
    obtain ⟨r,c⟩:=short_cycle_rotation ret i
    rw [r,c,pow_succ] at v
    change _≤K*shortCount B x*2^B
    have ge:G+3^shortCount B x=2^B:=Nat.sub_add_cancel gap.le
    nlinarith only [v,congrArg (·*(2*shortIter i x)) ge]
  let M:=T/(2*G)
  have pack:=window_packing ret first (M:=M) (fun i _=> (Nat.le_div_iff_mul_le (by omega : 0<2*G)).mpr (by nlinarith only [upper i])) t
  let p:=(cycleLanguage B t x).card
  change B≤p*(M/2^t+1) at pack
  change (B-p)*2^(t+1)*G≤p*T
  have pq:B-p≤p*(M/2^t):=by rw [Nat.mul_add,Nat.mul_one] at pack;omega
  have q:=Nat.mul_le_mul_right (2^t*(2*G)) pq
  have v:=Nat.div_mul_le_self M (2^t)
  have b:=Nat.div_mul_le_self T (2*G)
  change M*(2*G)≤T at b
  have c:=Nat.mul_le_mul_right (2*G) v
  have d:=Nat.mul_le_mul_left p (c.trans b)
  rw [pow_succ]
  nlinarith only [q,d]

end CollatzLib.CycleShape

namespace CollatzLib.CycleShape
open Collatz

private theorem blanket_height (i z:ℕ):
    2^i*(shortIter i z+1)≤3^i*(z+1) ∧ z≤2^i*shortIter i z:=by
  induction i generalizing z with
  | zero=>simp [shortIter]
  | succ i ih=>
    obtain ⟨clear,back⟩:=ih (shortStep z)
    have one:2*(shortStep z+1)≤3*(z+1) ∧ z≤2*shortStep z:=by
      have h:=short_factor_one z
      by_cases even:z%2=0 <;> simp [shortOdd,even] at h <;> omega
    rw [pow_succ,pow_succ];change _*(shortIter i (shortStep z)+1)≤_ ∧ _≤_*shortIter i (shortStep z)
    have c:=Nat.mul_le_mul_left (3^i) one.1
    constructor <;> nlinarith only [clear,back,one.2,c]

private theorem advance_fee {u n x m i:ℕ} (iu:i≤u)
    (enough:3^u*(x+1)≤2^u*(m+2^n)):shortIter i x<m+2^n:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le iu
  rw [pow_add,pow_add] at enough
  have cmp:2^d≤3^d:=Nat.pow_le_pow_left (by decide) _
  have ch:=Nat.mul_le_mul_left (3^i*(x+1)) cmp
  have cf:2^d*(3^i*(x+1))≤2^d*(2^i*(m+2^n)):=by
    nlinarith only [ch,enough]
  have c:= (Nat.mul_le_mul_left_iff (Nat.two_pow_pos d)).mp cf
  have h:=(blanket_height i x).1
  exact (Nat.mul_le_mul_left_iff (Nat.two_pow_pos i)).mp (h.trans c)

private theorem short_box_equal {x y m t:ℕ} (fx:m≤x) (fy:m≤y)
    (tx:x<m+2^t) (ty:y<m+2^t) (w:windowWord t x=windowWord t y):x=y:=by
  wlog le:x≤y generalizing x y
  · exact (this fy fx ty tx w.symm (by omega)).symm
  have d:=(Nat.modEq_iff_dvd' le).mp ((windowWord_eq_iff ..).mp w)
  by_contra ne
  have h:=Nat.le_of_dvd (show 0<y-x by omega) d
  omega

/-- At ANY chosen vertex, both its forward and backward neighborhoods
contribute DIFFERENT factors. No a priori restriction on excursions,
language, v₂, balanced shape, or heights elsewhere in the cycle. -/
theorem two_arm_language_floor {B x m n u v:ℕ} (ret:shortIter B x=x)
    (first:∀s,0<s → s<B → shortIter s x≠x)
    (floor_:∀i<B,m≤shortIter i x)
    (fit:u+v+1≤B)
    (forward:3^u*(x+1)≤2^u*(m+2^n))
    (backward:2^v*x<m+2^n):
    u+v+1≤(cycleLanguage B n x).card:=by
  let addr(j:ℕ):ℕ:=if j≤u then j else B-(j-u)
  have ib(j:ℕ)(h:j<u+v+1):addr j<B:=by dsimp [addr];split <;> omega
  have inject {i j:ℕ}(a:i<u+v+1)(b:j<u+v+1)(eq:addr i=addr j):i=j:=by
    dsimp [addr] at eq;split at eq <;> split at eq <;> omega
  have top(j:ℕ)(h:j<u+v+1):shortIter (addr j) x<m+2^n:=by
    by_cases ju:j≤u
    · simpa [addr,ju] using advance_fee ju forward
    · let d:=j-u
      have dv:d≤v:=by dsimp [d];omega
      have db:d≤B:=by omega
      have p:= (blanket_height d (shortIter (B-d) x)).2
      rw [←(short_add (B-d) d x).1,Nat.sub_add_cancel db,ret] at p
      have vv:2^d≤2^v:=Nat.pow_le_pow_right (by decide) dv
      have h:=lt_of_le_of_lt (p.trans (Nat.mul_le_mul_right x vv)) backward
      simpa [addr,ju,d] using h
  let F(i:Fin (u+v+1)):↥(cycleLanguage B n x):=
    ⟨windowWord n (shortIter (addr i.val) x),Finset.mem_image.mpr
      ⟨addr i.val,Finset.mem_range.mpr (ib i.val i.isLt),rfl⟩⟩
  have inj:Function.Injective F:=by
    intro i j eq
    have w:=congrArg Subtype.val eq
    have near:=short_box_equal (floor_ _ (ib _ i.isLt)) (floor_ _ (ib _ j.isLt))
      (top _ i.isLt) (top _ j.isLt) w
    exact Fin.ext (inject i.isLt j.isLt (phase_inj ret first (ib _ i.isLt) (ib _ j.isLt) near))
  simpa using Fintype.card_le_of_injective F inj

end CollatzLib.CycleShape

namespace CollatzLib.CycleShape
open Collatz

/-- A universal two-sided factor-complexity lower bound on primitive
cycles, without even a word-excursion assumption. The constant 65/24
arises from 3^41 < 2^65. -/
theorem language_65_per_24 {B x h r:ℕ} (ret:shortIter B x=x)
    (first:∀s,0<s → s<B → shortIter s x≠x)
    (bits:x+1≤2^h) (fit:65*r+1≤B):
    65*r+1≤(cycleLanguage B (h+24*r) x).card:=by
  have p:3^(41*r)≤2^(65*r):=by
    rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide) r
  have fw:3^(41*r)*(x+1)≤2^(41*r)*(0+2^(h+24*r)):=by
    have z:=Nat.mul_le_mul p bits
    simpa only [zero_add,←pow_add,show 65*r+h=41*r+(h+24*r) by omega] using z
  have bw:2^(24*r)*x<0+2^(h+24*r):=by
    simpa only [zero_add,pow_add,Nat.mul_comm (2^h) (2^(24*r))] using
      Nat.mul_lt_mul_of_pos_left (show x<2^h by omega) (Nat.two_pow_pos (24*r))
  have t:=two_arm_language_floor ret first (m:=0) (fun _ _=>Nat.zero_le _) (by omega : 41*r+24*r+1≤B) fw bw
  rwa [show 41*r+24*r+1=65*r+1 by omega] at t

/-- In particular a cyclic language with at most two new factors per
length on average forces an exponentially large seed in its period. -/
theorem two_linear_language_height {B x h r:ℕ} (ret:shortIter B x=x)
    (first:∀s,0<s → s<B → shortIter s x≠x)
    (bits:x+1≤2^h) (fit:65*r+1≤B) (linear:(cycleLanguage B (h+24*r) x).card≤2*(h+24*r)+1):
    17*r≤2*h:=by
  have z:=language_65_per_24 ret first bits fit
  omega
end CollatzLib.CycleShape
