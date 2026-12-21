import CollatzLib.SixAtlas
namespace CollatzLib.CycleShape.FiveRuns.SixPrice
namespace Radix
/-- Small linear expression language shared by the real semantics and
closed integer checks. Only bounded coefficient equality is certified. -/
inductive Lin where
| atom (i:Fin 33)
| zero
| add (a b:Lin)
| sub (a b:Lin)
| smul (n:Nat)(a:Lin)
deriving Inhabited

def Lin.atCoord (e:Lin)(j:Nat):ℤ:=
  match e with
  | .atom i=>if i.val=j then 1 else 0
  | .zero=>0
  | .add a b=>a.atCoord j+b.atCoord j
  | .sub a b=>a.atCoord j-b.atCoord j
  | .smul n a=>n*a.atCoord j

def Lin.value {R:Type*}[Ring R](e:Lin)(x:Nat→R):R:=
  match e with
  | .atom i=>x i.val
  | .zero=>0
  | .add a b=>a.value x+b.value x
  | .sub a b=>a.value x-b.value x
  | .smul n a=>(n:R)*a.value x

def Lin.mass :Lin→Nat
| .atom _=>1
| .zero=>0
| .add a b | .sub a b=>a.mass+b.mass
| .smul n a=>n*a.mass

theorem Lin.coord_bound (e:Lin)(j:Nat):(e.atCoord j).natAbs ≤ e.mass:=by
  induction e with
  | atom i=>simp only [Lin.atCoord,Lin.mass];split <;> decide
  | zero=>exact Nat.zero_le _
  | add a b hq hr=>exact (Int.natAbs_add_le ..).trans (Nat.add_le_add hq hr)
  | sub a b hq hr=>
    change (a.atCoord j-b.atCoord j).natAbs ≤ a.mass+b.mass
    rw [sub_eq_add_neg];apply (Int.natAbs_add_le ..).trans
    simpa only [Int.natAbs_neg] using Nat.add_le_add hq hr
  | smul n a h=>simpa only [atCoord,Lin.mass,Int.natAbs_mul,Int.natAbs_natCast] using Nat.mul_le_mul_left n h

theorem Lin.expand {R:Type*}[CommRing R](e:Lin)(x:Nat→R):
    e.value x=∑i∈Finset.range 33,(e.atCoord i:R)*x i:=by
  induction e with
  | atom j=>
    simp [Lin.value,Lin.atCoord,Finset.sum_ite_eq,Finset.mem_range.mpr j.isLt,ite_mul]
  | zero=>simp [Lin.value,Lin.atCoord]
  | add a b hq hr=>simp only [value,atCoord,Int.cast_add,add_mul,Finset.sum_add_distrib,hq,hr]
  | sub a b hq hr=>simp only [value,atCoord,Int.cast_sub,sub_mul,Finset.sum_sub_distrib,hq,hr]
  | smul n a h=>simp only [value,atCoord,Int.cast_mul,Int.cast_natCast,h,Finset.mul_sum,mul_assoc]

/-- Exact radix identity. An integer polynomial with all coefficients
of magnitude strictly smaller than B cannot vanish at B unless every
coefficient is zero. This also covers negative coefficients. -/
theorem digits_zero (B:Nat)(bp:0 < B)(n:Nat)(f:Nat→ℤ)
    (small:∀i,i < n→(f i).natAbs < B)
    (eq:(∑i∈Finset.range n,f i*(B:ℤ)^i)=0):∀i,i < n→f i=0:=by
  induction n generalizing f with
  | zero=>omega
  | succ n ih=>
    let tail:=∑i∈Finset.range n,f (i+1)*(B:ℤ)^i
    have z:f 0+tail*B=0:=by
      rw [Finset.sum_range_succ'] at eq
      dsimp only [tail];rw [Finset.sum_mul]
      simp only [pow_succ,mul_assoc,pow_zero,mul_one] at eq ⊢
      linarith only [eq]
    have dv:(B:ℤ)∣f 0:=⟨-tail,by linear_combination z⟩
    have cap:=small 0 (Nat.zero_lt_succ _)
    have nz:f 0=0:=by
      by_contra hn;exact (Nat.not_le_of_lt cap) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.ofNat_dvd_left.mp dv))
    rw [nz,zero_add] at z
    have tt:tail=0:=(mul_eq_zero.mp z).resolve_right (by exact_mod_cast bp.ne')
    intro i il
    cases i with
    | zero=>exact nz
    | succ i=>exact ih (fun i=>f (i+1)) (fun i hi=>small _ (by omega)) tt i (by omega)

def base:Nat:=2^96
def check (e:Lin):Bool:=decide (e.mass < base ∧ e.value (R:=Int) (fun i=>(base:ℤ)^i)=0)
theorem check_sound {e:Lin}(hc:check e=true)(x:Nat→ℝ):e.value x=0:=by
  obtain ⟨le,eq⟩:=of_decide_eq_true hc
  rw [Lin.expand] at eq
  have z:=digits_zero base (by decide) 33 (e.atCoord) (fun i _=>(e.coord_bound i).trans_lt le) (by simpa using eq)
  rw [Lin.expand];apply Finset.sum_eq_zero;intro i hi;rw [z i (Finset.mem_range.mp hi)];simp
end Radix
end CollatzLib.CycleShape.FiveRuns.SixPrice
