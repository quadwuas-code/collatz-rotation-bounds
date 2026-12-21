import CollatzLib.MixedFlanks
namespace CollatzLib.CycleShape.TurnSpread
open CollatzLib.BasinWordBarrier
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

theorem offset_terms (w:List Nat):
    offset w=∑j∈Finset.range w.length,3^(w.length-1-j)*2^(clock (w.take j)):=by
  induction w with
  | nil=>simp [offset]
  | cons e w ih=>
    rw [offset,ih,Finset.mul_sum,List.length_cons,Finset.sum_range_succ']
    simp only [List.take_zero,clock,Nat.pow_zero,Nat.mul_one,Nat.sub_zero,Nat.add_sub_cancel,
      List.take_succ_cons,Nat.pow_add]
    rw [Nat.add_comm]
    apply congrArg (·+3^w.length)
    apply Finset.sum_congr rfl
    intro j _
    rw [show w.length-(j+1)=w.length-1-j by omega]
    ring

/-- Number of prefix checkpoints where the outgoing accumulated clock
strictly overtakes its companion in the entering block. -/
def overCount (v w:List Nat):Nat:=∑j∈Finset.range v.length,
   if clock (w.take j)<clock (v.take j) then 1 else 0

/-- When a protected outgoing prefix has 2^S≤2·3^j, it supplies less
than two thirds of a unit of normalized block price at each overtaking. -/
theorem offset_charge (v w:List Nat)(len:v.length=w.length)
    (guard:∀j<v.length,2^(clock (v.take j))≤2*3^j):
    3*offset v+overCount v w≤3*offset w+2*3^v.length*overCount v w:=by
  let a:=v.length
  have each (j:Nat)(hj:j∈Finset.range a):
      3*(3^(a-1-j)*2^(clock (v.take j)))+(if clock (w.take j)<clock (v.take j) then 1 else 0)≤
      3*(3^(a-1-j)*2^(clock (w.take j)))+2*3^a*(if clock (w.take j)<clock (v.take j) then 1 else 0):=by
    have ja:=Finset.mem_range.mp hj
    split <;> rename_i change_
    · have price:=Nat.mul_le_mul_left (3*3^(a-1-j)) (guard j ja)
      have id:3*3^(a-1-j)*(2*3^j)=2*3^a:=by
        calc
          _=2*(3^((a-1-j)+j)*3):=by rw [Nat.pow_add];ring
          _=_:=by rw [←Nat.pow_succ,show (a-1-j+j).succ=a by omega]
      rw [id,Nat.mul_assoc] at price
      have pos:0<3*(3^(a-1-j)*2^(clock (w.take j))):=by positivity
      simp only [Nat.mul_one];omega
    · have z:=Nat.mul_le_mul_left (3*3^(a-1-j)) (Nat.pow_le_pow_right (by decide:0<2) (by omega:clock (v.take j)≤clock (w.take j)))
      rw [Nat.mul_assoc,Nat.mul_assoc] at z;simpa using z
  have total:=Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at total
  simpa only [offset_terms,overCount,←len,a] using total

/-- Exact simultaneous cost at the global minimum with matched clocks.
In particular no controlled small mismatch assumption is made about the
rest of either block or the remainder of the period. -/
theorem min_tie_charge {m x y:Nat}(v w:List Nat)(len:v.length=w.length)(clk:clock v=clock w)
    (out:Follows v m y)(inc:Follows w x m)(mpos:0<m)(xm:m<x)(ym:m<y)
    (guard:∀j<v.length,2^(clock (v.take j))≤2*3^j):
    3*(x+y-2*m)<2*overCount v w:=by
  let p:=3^v.length;let q:=2^(clock v)
  let d:=overCount v w;let X:=x-m;let Y:=y-m
  have qin:=word_affine inc;rw [←len,←clk] at qin
  have qo:=word_affine out
  change q*m=p*x+offset w at qin
  change q*y=p*m+offset v at qo
  have pq:p<q:=by
    have sm:p*m<p*x:=Nat.mul_lt_mul_of_pos_left xm (by dsimp [p];positivity)
    apply (Nat.mul_lt_mul_right mpos).mp;omega
  have xeq:m+X=x:=by dsimp only [X];omega
  have yeq:m+Y=y:=by dsimp only [Y];omega
  have id:offset v=offset w+p*X+q*Y:=by
    rw [←xeq,Nat.mul_add] at qin
    rw [←yeq,Nat.mul_add] at qo
    omega
  have main:=offset_charge v w len guard
  change 3*offset v+d≤3*offset w+2*p*d at main
  rw [id] at main
  have pos:0<p:=by dsimp [p];positivity
  have dx:0<X:=by dsimp [X];omega
  have dd:0<d:=by
    by_contra! bad;rw [show d=0 by omega] at main
    have xp:=Nat.mul_pos pos dx;omega
  have yy:=Nat.mul_le_mul_right Y pq.le
  have e:p*(3*(X+Y))<p*(2*d):=by nlinarith only [main,dd,yy]
  have z:3*(X+Y)<2*d:=(Nat.mul_lt_mul_left pos).mp e
  have eq:X+Y=x+y-2*m:=by omega
  rwa [eq] at z

theorem min_tie_distinct {m x y:Nat}(v w:List Nat)(len:v.length=w.length)(clk:clock v=clock w)
    (out:Follows v m y)(inc:Follows w x m)(xm:m<x)(ym:m<y)(ne:x≠y)
    (xx:¬3∣x)(yy:¬3∣y)(mm:¬3∣m)
    (guard:∀j<v.length,2^(clock (v.take j))≤2*3^j):
    13≤overCount v w:=by
  have om:=out.odd_start;have ox:=inc.odd_start
  have endodd {l:List Nat}{r z:Nat}(h:Follows l r z):z%2=1:=by induction h <;> assumption
  have oy:=endodd out
  have x3:x%3≠0:=fun h=>xx (Nat.dvd_of_mod_eq_zero h)
  have y3:y%3≠0:=fun h=>yy (Nat.dvd_of_mod_eq_zero h)
  have m3:m%3≠0:=fun h=>mm (Nat.dvd_of_mod_eq_zero h)
  have cost:=min_tie_charge v w len clk out inc (by omega) xm ym guard
  have spacing:8≤x+y-2*m:=by
    by_contra! bad
    have d:(x=m+2 ∧ y=m+4) ∨ (y=m+2 ∧ x=m+4):=by omega
    have res:(m%3=1 ∨ m%3=2):=by omega
    have modid:=Nat.mod_add_div m 3
    have impossible:(¬3∣m+2)→(¬3∣m+4)→False:=by
      intro n two
      rcases res with V|V
      · exact n ⟨m/3+1,by omega⟩
      · exact two ⟨m/3+2,by omega⟩
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact impossible xx yy
    · exact impossible yy xx
  omega
end CollatzLib.CycleShape.TurnSpread
