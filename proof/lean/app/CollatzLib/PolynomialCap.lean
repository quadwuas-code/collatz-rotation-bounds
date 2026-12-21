import CollatzLib.PrimitiveCensus
namespace CollatzLib.CycleShape.PolynomialRows
open Collatz
set_option maxRecDepth 24000
set_option maxHeartbeats 150000

/-- A deliberately loose but explicit polynomial in R=2^s. Raw period
fuel and a uniform true-minimum limit apply to all A≤R together. -/
def cap (s:Nat):Nat:=2^(157*s+630)
def fuel (s:Nat):Nat:=1800*cap s

private theorem cp (s:Nat):2^s*2^(156*s+630)=cap s:=by rw [←Nat.pow_add];congr 1;omega

private theorem positive_A {A:Nat}(w:RowReturn A):0<A:=by
  have h:=cycle_has_odd w.hn w.hk w.ret
  rw [w.odd] at h
  exact Nat.pos_of_mul_pos_right h

/-- A true lower bound for all odd vertices (in particular the true
minimum) and the least *ordinary* period are both polynomially bounded
in the reduced odd count; no prior bound on the count multiplier. -/
theorem bounds {A s m:Nat}(w:RowReturn A)(size:A≤2^s)(mp:0 < m)(minimum:∀z∈w.odds,m≤z):
    m≤cap s ∧ w.k≤fuel s:=by
  let K:Nat:=2^(156*s+630)
  have kp:0<K:=Nat.two_pow_pos _
  have rk:=pole_row_cost (positive_A w) size
  have kcast:(K:ℝ)=(2:ℝ)^(156*s+630):=by dsimp only [K];rw [Nat.cast_pow,Nat.cast_ofNat]
  have rk':1<(K:ℝ)*rowCost A:=by rw [kcast];exact rk
  have zcard:w.odds.card=A*w.g:=by
    change (oddValues w.k w.n).toFinset.card=_
    rw [List.toFinset_card_of_nodup (oddValues_nodup w.k w.n (fun _ hi _ hj he=>no_early_repetition w.ret w.first hi hj he)),oddValues_length,w.odd]
  have upper:(∑z∈w.odds,(1:ℝ)/z)≤((A:ℝ)*w.g)/m:=by
    calc
      _≤∑_∈w.odds,(1:ℝ)/m:=by
        apply Finset.sum_le_sum;intro z h
        exact one_div_le_one_div_of_le (by exact_mod_cast mp) (by exact_mod_cast minimum z h)
      _=_:=by simp [div_eq_mul_inv,zcard]
  have l:=w.full_cost_le.trans upper
  have gp:0<(w.g:ℝ):=by exact_mod_cast w.hg
  have MR:0<(m:ℝ):=by exact_mod_cast mp
  have am:(3:ℝ)*rowCost A*m≤A:=by
    have h:3*((w.g:ℝ)*rowCost A)*m≤A*w.g:=(le_div_iff₀ MR).mp l
    by_contra! neg
    have pos:=mul_pos (sub_pos.mpr neg) gp
    nlinarith only [h,pos]
  have hA:3*m<A*K:=by
    have h:=mul_le_mul_of_nonneg_right am (Nat.cast_nonneg (α:=ℝ) K)
    have j:=mul_lt_mul_of_pos_right rk' (show 0<3*(m:ℝ) by positivity)
    have ans:(3:ℝ)*m<A*K:=by nlinarith only [h,j]
    exact_mod_cast ans
  have capA:A*K≤cap s:=by
    exact (Nat.mul_le_mul_right K size).trans_eq (cp s)
  have q:=primitive_family_census ({()} : Finset Unit) (fun _=>A) (fun _=>w) s 0
    (by intro _ _;exact size) (by
      intro _ _ z hz
      obtain ⟨i,_,eq,_⟩:=oddValues_mem (List.mem_toFinset.mp hz)
      exact eq ▸ iter_pos i w.hn)
    (by intro a _ b _ neq;exact (neq (Subsingleton.elim ..)).elim)
  have gbound:(w.g:ℝ)≤600*K:=by
    have b:3*(w.g:ℝ)≤(K:ℝ)*(23328/13):=by
      rw [kcast];simp only [Finset.sum_singleton,pow_zero,mul_one] at q;exact q
    nlinarith only [b,Nat.cast_nonneg (α:=ℝ) K]
  have capg:w.g≤600*K:=by exact_mod_cast gbound
  have raw:=fixed_count_length w.hn w.ret
  rw [w.odd] at raw
  refine ⟨by omega,?_⟩
  calc
    _≤3*(A*w.g):=raw
    _≤3*(A*(600*K)):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ capg)
    _=1800*(A*K):=by ring
    _≤_:=Nat.mul_le_mul_left 1800 capA

end CollatzLib.CycleShape.PolynomialRows
