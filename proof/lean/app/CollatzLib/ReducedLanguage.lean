import CollatzLib.FactorExclusion
import CollatzLib.CycleBounds

namespace CollatzLib.CycleShape
open Collatz

/-- Minimum ceiling uses the REDUCED exponents even if the primitive
orbit passes the same rational slope many times. -/
theorem reduced_minimum_fee {B x m a b g:ℕ} (xp:0<x) (mp:0<m) (gp:0<g)
    (ret:shortIter B x=x) (floor_:∀i<B,m≤shortIter i x)
    (he:B=b*g) (od:shortCount B x=a*g) (gap:3^shortCount B x<2^B):
    (3*m+1)*(2^b-3^a)≤a*2^b:=by
  have ap:0<a:=by
    by_contra! z;have az:a=0:=by omega
    have ub:=mult_floor B x m floor_
    rw [ret,od,az] at ub
    simp at ub
    have zg:=gap
    rw [od,az] at zg
    simp only [Nat.zero_mul,pow_zero] at zg
    have u:=Nat.mul_lt_mul_of_pos_right zg xp
    nlinarith only [ub,u]
  have upper:=mult_floor B x m floor_
  rw [ret,od,he] at upper
  have us:(2^b*m^a)^g≤((3*m+1)^a)^g:=by
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul]
    exact (Nat.mul_le_mul_right_iff xp).mp upper
  have cmp:2^b*m^a≤(3*m+1)^a:=by
    by_contra! bad;exact (not_lt_of_ge us) (Nat.pow_lt_pow_left bad gp.ne')
  have gpos:3^a<2^b:=by
    by_contra! no
    have n:=Nat.pow_le_pow_left no g
    rw [←pow_mul,←pow_mul,←he,←od] at n
    omega
  let U:=3*m+1
  by_cases al:a≤U
  · obtain ⟨j,aj⟩:=Nat.exists_eq_succ_of_ne_zero ap.ne'
    let t:=U-a
    have rel:t+a=U:=Nat.sub_add_cancel al
    have inc:U^a≤(3*m)^a+a*U^j:=by rw [aj];exact pow_inc (3*m) j
    have mul:=Nat.mul_le_mul_left U inc
    have u:U^j*U=U^a:=by rw [aj,pow_succ]
    have ur:U*(3*m)^a=U*3^a*m^a:=by rw [mul_pow];ring
    have tbound:t*U^a≤U*(3*m)^a:=by
      have r:=congrArg (·*U^a) rel
      have rr:=congrArg (·*a) u
      nlinarith only [mul,r,rr]
    have product: t*(2^b*m^a)≤U*3^a*m^a:=(Nat.mul_le_mul_left t cmp).trans (ur ▸ tbound)
    have c:t*2^b≤U*3^a:=by
      apply (Nat.mul_le_mul_right_iff (Nat.pow_pos mp)).mp;simpa only [Nat.mul_assoc] using product
    have g:(2^b-3^a)+3^a=2^b:=Nat.sub_add_cancel gpos.le
    change U*(2^b-3^a)≤a*2^b
    nlinarith only [c,congrArg (·*2^b) rel,congrArg (U*·) g]
  · exact Nat.mul_le_mul (by omega:U≤a) (Nat.sub_le ..)

private theorem coarse_bits (b:ℕ):b+1≤2^(b/128+7):=by
  let q:=b/128
  have a:q+1≤2^q:=by
    induction q with
    | zero=>decide
    | succ k ih=>rw [pow_succ];have :=Nat.two_pow_pos k;omega
  have mx:=Nat.mod_lt b (by decide:0<128)
  have eq:=Nat.mod_add_div b 128
  dsimp [q] at a
  rw [pow_add]
  change b+1≤2^(b/128)*128
  omega

private theorem mult_bits {B x a b g:ℕ} (xp:0<x) (gp:0<g)
    (ret:shortIter B x=x) (bottom:∀i<B,x≤shortIter i x)
    (he:B=b*g) (od:shortCount B x=a*g) (gap:3^shortCount B x<2^B):
    x+1≤2^(b+(b/128+7)):=by
  have m:=reduced_minimum_fee xp xp gp ret bottom he od gap
  have rg:3^a<2^b:=by
    by_contra! no
    have n:=Nat.pow_le_pow_left no g;rw [←pow_mul,←pow_mul,←he,←od] at n;omega
  have lower:=Nat.le_mul_of_pos_right (3*x+1) (Nat.sub_pos_of_lt rg)
  have order:=shortCount_le B x
  rw [od,he] at order
  have ab:=(Nat.mul_le_mul_right_iff gp).mp order
  have cb:=coarse_bits b
  have pb:0<2^b:=Nat.two_pow_pos _
  have cap:=Nat.mul_le_mul_right (2^b) (show a+1≤2^(b/128+7) by omega)
  rw [pow_add]
  nlinarith only [m,lower,cap,pb]

/-- For arbitrary large periods with a shared count multiplier of at
least 66, EXCLUDE all low-complexity words at every period, not just the
numerical range of the fixed Farey certificates. No logarithm lower
bound or external library is used. -/
theorem factor_thirteen_fifths_multiplier {B x a b g:ℕ} (xp:0<x) (mult:66≤g)
    (ret:shortIter B x=x) (first:∀s,0<s → s<B → shortIter s x≠x)
    (bottom:∀i<B,x≤shortIter i x) (he:B=b*g) (od:shortCount B x=a*g)
    (gap:3^shortCount B x<2^B) (lo:971≤shortCount B x):
    ∃n,13*n+5<5*(cycleLanguage B n x).card:=by
  by_cases little:shortCount B x<8883004169223466129
  · obtain ⟨n,_,h⟩:=factor_language_over_thirteen_fifths xp ret first bottom gap lo little
    exact ⟨n,h⟩
  let h:=b+(b/128+7)
  have bits:x+1≤2^h:=mult_bits xp (by omega) ret bottom he od gap
  have gl:=Nat.mul_le_mul_left b mult
  have lim:=shortCount_le B x
  have fit:65*(h+1)+1≤B:=by
    dsimp [h];rw [←he] at gl;omega
  have c:=language_65_per_24 ret first bits fit
  exact ⟨h+24*(h+1),by omega⟩

/-- At multiplier eight, the weaker slope 2 is already excluded at
every period. All coprime-count cases remain open in the unbounded
formal argument. -/
theorem factor_double_multiplier {B x a b g:ℕ} (xp:0<x) (mult:8≤g)
    (ret:shortIter B x=x) (first:∀s,0<s → s<B → shortIter s x≠x)
    (bottom:∀i<B,x≤shortIter i x) (he:B=b*g) (od:shortCount B x=a*g)
    (gap:3^shortCount B x<2^B) (lo:971≤shortCount B x):
    ∃n,2*n+1<(cycleLanguage B n x).card:=by
  by_cases little:shortCount B x<8883004169223466129
  · obtain ⟨n,_,h⟩:=factor_language_over_thirteen_fifths xp ret first bottom gap lo little
    exact ⟨n,by omega⟩
  let h:=b+(b/128+7)
  let r:=(B-1)/65
  have bits:x+1≤2^h:=mult_bits xp (by omega) ret bottom he od gap
  have gl:=Nat.mul_le_mul_left b mult
  rw [←he] at gl
  have lim:=shortCount_le B x
  have fit:65*r+1≤B:=by dsimp [r];omega
  have budget:2*h<17*r:=by dsimp [r,h];omega
  have c:=language_65_per_24 ret first bits fit
  exact ⟨h+24*r,by omega⟩
end CollatzLib.CycleShape
