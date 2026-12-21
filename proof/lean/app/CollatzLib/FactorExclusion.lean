import CollatzLib.FactorGateConstants

namespace CollatzLib.CycleShape
open Collatz

theorem mult_floor (t x m:ℕ) (floor_:∀j<t,m≤shortIter j x):
    2^t*m^shortCount t x*shortIter t x ≤ (3*m+1)^shortCount t x*x:=by
  induction t generalizing x with
  | zero=>simp [shortIter,shortCount]
  | succ t ih=>
    let y:=shortStep x
    let o:=shortOdd x
    let c:=shortCount t y
    have h:=ih y (fun j jh=>floor_ (j+1) (by omega))
    change 2^t*m^c*shortIter t y≤(3*m+1)^c*y at h
    have on:2*m^o*y≤(3*m+1)^o*x:=by
      have f:=floor_ 0 (by omega)
      change m≤x at f
      have eq:2*y=3^o*x+o:=short_factor_one x
      by_cases even:x%2=0
      · have z:o=0:=by simp [o,shortOdd,even]
        rw [z] at eq ⊢;simp at eq ⊢;omega
      · have z:o=1:=by simp [o,shortOdd,even]
        rw [z] at eq ⊢;simp only [pow_one] at eq ⊢
        nlinarith only [congrArg (m*·) eq,f]
    change 2^(t+1)*m^(o+c)*shortIter t y≤(3*m+1)^(o+c)*x
    rw [pow_succ,pow_add,pow_add]
    have h1:=Nat.mul_le_mul_left (2*m^o) h
    have h2:=Nat.mul_le_mul_left ((3*m+1)^c) on
    nlinarith only [h1,h2]

/-- A Farey bracket prices the minimum of ANY primitive shortcut cycle
before doing any bounded search. -/
theorem shortcut_farey_floor {B x m p q u v:ℕ} (xp:0<x) (qp:0<q)
    (ap:0<shortCount B x) (ret:shortIter B x=x) (gap:3^shortCount B x<2^B)
    (floor_:∀j<B,m≤shortIter j x)
    (lo:2^p≤3^q) (hi:(3*m+1)^v<2^u*m^v) (det:u*q=p*v+1):
    q+v≤shortCount B x:=by
  let a:=shortCount B x
  have bound:=mult_floor B x m floor_
  rw [ret] at bound
  have upper:2^B*m^a≤(3*m+1)^a:=(Nat.mul_le_mul_right_iff xp).mp bound
  have swap (x y z:ℕ):(x^y)^z=(x^z)^y:=by rw [←pow_mul,Nat.mul_comm,pow_mul]
  have l:p*a<q*B:=by
    by_contra! no
    have s:=Nat.pow_lt_pow_left gap qp.ne'
    have t:=Nat.pow_le_pow_right (by decide:0<2) no
    rw [Nat.mul_comm q,pow_mul,pow_mul] at t
    have w:=Nat.pow_le_pow_left lo a
    change (3^a)^q<(2^B)^q at s
    rw [swap 3 a q] at s
    omega
  have r:v*B<u*a:=by
    by_contra! no
    have s:=Nat.pow_le_pow_left upper v
    have t:=Nat.pow_lt_pow_left hi ap.ne'
    rw [mul_pow,swap m a v,swap (3*m+1) a v] at s
    rw [mul_pow] at t
    have f:=s.trans_lt t
    have z:(2^B)^v<(2^u)^a:=(Nat.lt_of_mul_lt_mul_right f)
    rw [←pow_mul,←pow_mul,Nat.mul_comm B,Nat.mul_comm u] at z
    exact (not_lt_of_ge (Nat.pow_le_pow_right (by decide:0<2) (by simpa only [Nat.mul_comm a] using no))) z
  have s:=Nat.mul_le_mul_left v (Nat.succ_le_of_lt l)
  have t:=Nat.mul_le_mul_left q (Nat.succ_le_of_lt r)
  nlinarith only [s,t,congrArg (fun z=>z*a) det]

theorem bit_gate {B x p q u v h:ℕ} (xp:0<x) (qp:0<q)
    (ap:0<shortCount B x) (ret:shortIter B x=x) (gap:3^shortCount B x<2^B)
    (floor_:∀j<B,x≤shortIter j x) (count:shortCount B x<q+v)
    (lo:2^p≤3^q) (hi:(3*2^h+1)^v<2^u*(2^h)^v) (det:u*q=p*v+1):
    x+1≤2^h:=by
  by_contra! bad
  have f:=shortcut_farey_floor xp qp ap ret gap (fun j jb=>(show 2^h≤x by omega).trans (floor_ j jb)) lo hi det
  omega

private theorem short_halves_price {B a:ℕ} (ap:0<a) (gap:3^a<2^B):3*a<2*B:=by
  apply (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp
  calc
    2^(3*a)=(2^3)^a:=pow_mul .. 
    _ < (3^2)^a:=Nat.pow_lt_pow_left (by decide) ap.ne'
    _ = (3^a)^2:=by rw [←pow_mul,←pow_mul,Nat.mul_comm]
    _ < (2^B)^2:=Nat.pow_lt_pow_left gap (by decide)
    _ = 2^(2*B):=by rw [←pow_mul,Nat.mul_comm]

/-- Certified range, no unformalized linear forms assumption. For every
primitive integral cycle in these rows, at one explicit scale its cyclic
word has strictly more than (13/5)n+1 distinct factors. No balance nor
an orbit-width hypothesis is used. -/
theorem factor_language_over_thirteen_fifths {B x:ℕ} (xp:0<x)
    (ret:shortIter B x=x)
    (first:∀s,0<s → s<B → shortIter s x≠x)
    (bottom:∀j<B,x≤shortIter j x)
    (gap:3^shortCount B x<2^B)
    (lo:971≤shortCount B x) (hi:shortCount B x<8883004169223466129):
    ∃n, n∈([499,824,4024]:List ℕ) ∧ 13*n+5<5*(cycleLanguage B n x).card:=by
  let a:=shortCount B x
  have ap:0<a:=by dsimp [a];omega
  have length:=short_halves_price ap gap
  change 3*a<2*B at length
  change 971≤a at lo
  change a<8883004169223466129 at hi
  by_cases small:a<1636
  · have bits:=bit_gate xp (by decide:0<665) ap ret gap bottom
      (by simpa [a] using small:shortCount B x<665+971) factor_gate_lolow factor_gate_smallupper (by decide)
    have t:=language_65_per_24 ret first bits (by omega:65*20+1≤B)
    change 1301≤(cycleLanguage B 499 x).card at t
    exact ⟨499,by simp,by omega⟩
  by_cases medium:a<16266
  · have bits:=bit_gate xp (by decide:0<665) ap ret gap bottom
      (by simpa [a] using medium:shortCount B x<665+15601) factor_gate_lolow factor_gate_midupper (by decide)
    have t:=language_65_per_24 ret first bits (by omega:65*33+1≤B)
    change 2146≤(cycleLanguage B 824 x).card at t
    exact ⟨824,by simp,by omega⟩
  · have bits:=bit_gate xp (by decide:0<4242721909926539673) ap ret gap bottom
      (by simpa [a] using hi:shortCount B x<4242721909926539673+4640282259296926456)
      factor_gate_lower factor_gate_upper (by decide)
    have t:=language_65_per_24 ret first bits (by omega:65*161+1≤B)
    change 10466≤(cycleLanguage B 4024 x).card at t
    exact ⟨4024,by simp,by omega⟩

end CollatzLib.CycleShape
