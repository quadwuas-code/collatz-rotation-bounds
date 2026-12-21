import CollatzLib.GiantValuation
namespace CollatzLib.CycleShape.OddRoof
open Collatz

private theorem grow_along (X:Nat→Nat)(grow:∀j,X (j+1)≤2*X j)(i t:Nat):X (i+t)≤2^t*X i:=by
  induction t with
  | zero=>simp
  | succ t ih=>
    have v:=grow (i+t);rw [Nat.pow_succ];change X ((i+t)+1)≤_
    nlinarith only [v,Nat.mul_le_mul_left 2 ih]

/-- A high point reached from a true minimum supplies a *long high
interval*, not merely a single large phase. This is the local input
to Weaver's finite-window theorem. No part of that theorem is assumed. -/
theorem high_window (X:Nat→Nat)(minimum:∀j,X 0≤X j)(grow:∀j,X (j+1)≤2*X j)
    {K u h:Nat}(up:0<u)(peak:2^((K+1)*u+1)≤X h):
    ∃i,2^u≤X i ∧ ∀j,j≤K*(X i).log2→ X i≤(X (i+j))^2:=by
  classical
  by_cases init:2^u≤X 0
  · refine ⟨0,init,?_⟩;intro j _
    have low:=minimum j;have p:=Nat.pow_pos (by decide:0<2) (n:=u)
    simp only [Nat.zero_add]
    exact low.trans (by nlinarith only [Nat.mul_le_mul_left (X j) (show 1≤X j by omega)])
  let S:=(Finset.range (h+1)).filter (fun j=>X j<2^u)
  have sn:S.Nonempty:=⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega⟩⟩
  let v:=S.max' sn;let i:=v+1
  have vm:=Finset.mem_filter.mp (Finset.max'_mem S sn)
  have vh:v≤h:=by have e:=Finset.mem_range.mp vm.1;omega
  have low:X v<2^u:=vm.2
  have uh:u≤(K+1)*u+1:=by rw [Nat.add_mul];omega
  have top:2^u≤X h:=(Nat.pow_le_pow_right (by decide) uh).trans peak
  have ii:i≤h:=by
    dsimp only [i];by_contra! b
    have e:v=h:=by omega
    rw [e] at low;omega
  have arc (j:Nat)(ij:i≤j)(jh:j≤h):2^u≤X j:=by
    by_contra! b
    have mem:j∈S:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),b⟩
    have z:j≤v:=Finset.le_max' S j mem;dsimp [i] at ij;omega
  have floor:=arc i le_rfl ii
  have ceiling:X i<2^(u+1):=by
    have z:=grow v;change X i≤2*X v at z;rw [pow_succ];omega
  have xp:0<X i:=(Nat.two_pow_pos _).trans_le floor
  have log:(X i).log2=u:=by
    have lower: u≤(X i).log2:=(Nat.le_log2 xp.ne').mpr floor
    have upper:(X i).log2<u+1:=(Nat.log2_lt xp.ne').mpr ceiling;omega
  have length:K*u≤h-i:=by
    by_contra! b
    have z:=grow_along X grow i (h-i);rw [Nat.add_sub_of_le ii] at z
    have m:=Nat.mul_lt_mul_of_pos_left ceiling (Nat.two_pow_pos (h-i))
    rw [←Nat.pow_add] at m
    have e:h-i+(u+1)≤(K+1)*u+1:=by rw [Nat.add_mul];omega
    have pp:=Nat.pow_le_pow_right (by decide:0<2) e;omega
  refine ⟨i,floor,?_⟩
  intro j jd;rw [log] at jd
  have nxt:=arc (i+j) (by omega) (by omega)
  have p:2≤2^u:=Nat.pow_le_pow_right (by decide:0<2) up
  have s:=Nat.mul_le_mul p nxt
  rw [Nat.pow_succ] at ceiling
  nlinarith only [ceiling,s,Nat.mul_le_mul nxt nxt,Nat.mul_le_mul_left (2^u) p]
end CollatzLib.CycleShape.OddRoof
