import CollatzLib.SixApplyTerms
namespace CollatzLib.CycleShape.FiveRuns.Window
open Collatz
noncomputable def jump (p:Panel):Nat:=p.dx+p.dy
theorem jump_pos (p:Panel):0 < jump p:=by dsimp only [jump];rcases p.extras with ⟨_,h⟩|⟨h,_⟩ <;> omega

theorem diff_abs (p:Panel):((2:ℤ)^p.dx-2^p.dy).natAbs=2^jump p-1:=by
  have mag (e:Nat):((2:ℤ)^e-1).natAbs=(2:Nat)^e-1:=by
    have ce:(((2:Nat)^e-1:Nat):ℤ)=(2:ℤ)^e-1:=by
      rw [Nat.cast_sub (Nat.two_pow_pos e)];push_cast;rfl
    rw [←ce,Int.natAbs_natCast]
  rcases p.extras with ⟨dx,_⟩|⟨_,dy⟩
  · rw [show (2:ℤ)^p.dx-2^p.dy= -(2^p.dy-2^p.dx) by ring,Int.natAbs_neg];simpa [jump,dx] using mag p.dy
  · simpa [jump,dy] using mag p.dx

noncomputable def feeBundle (p:Panel)(u z:Nat):Nat:=if z=0 then (2^jump p-1)*u else u^2
theorem bundle_factors (p:Panel)(u z:Nat):factors (bundle p.dx p.dy u z)=feeBundle p u z:=by
  by_cases h:z=0
  · simp [bundle,h,factors,Mon.size,Int.natAbs_mul,diff_abs,feeBundle]
  · simp [bundle,h,factors,Mon.size,feeBundle,pow_two]

noncomputable def bigTerm (p:Panel)(u z:Nat):Mon:=if z=0 then ⟨0,0,((2:ℤ)^p.dx-2^p.dy)*(u:ℤ)⟩
  else if p.dx=0 then ⟨p.dy,0,-(u:ℤ)⟩ else ⟨p.dx,0,(u:ℤ)⟩
theorem big_in (p:Panel)(u z:Nat):bigTerm p u z ∈ bundle p.dx p.dy u z:=by
  by_cases h:z=0 <;> by_cases dx:p.dx=0 <;> simp [bigTerm,bundle,h,dx]
theorem big_pure (p:Panel)(u z:Nat):(bigTerm p u z).th=0:=by
  by_cases h:z=0 <;> by_cases dx:p.dx=0 <;> simp [bigTerm,h,dx]
theorem big_abs (p:Panel)(u z:Nat):(bigTerm p u z).val.natAbs=(if z=0 then 2^jump p-1 else 2^jump p)*u:=by
  rw [Mon.abs_eq]
  by_cases h:z=0
  · simp [bigTerm,h,Mon.size,Int.natAbs_mul,diff_abs]
  · rcases p.extras with ⟨dx,dy⟩|⟨dx,dy⟩
    · simp [bigTerm,h,dx,jump,Mon.size]
    · simp [bigTerm,h,dy,dx.ne',jump,Mon.size]

theorem bundle_nz (p:Panel){u:Nat}(up:0 < u)(z:Nat){v:Mon}(mem:v∈bundle p.dx p.dy u z):0 < v.size:=by
  have jp:=jump_pos p;have two:1 < (2:Nat)^jump p:=Nat.one_lt_pow jp.ne' (by decide)
  by_cases h:z=0
  · simp only [bundle,h,ite_true,List.mem_singleton] at mem;subst v
    change 0 < (((2:ℤ)^p.dx-2^p.dy)*(u:ℤ)).natAbs
    rw [Int.natAbs_mul,diff_abs,Int.natAbs_natCast]
    exact Nat.mul_pos (by omega) up
  · simp only [bundle,if_neg h,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> simpa [Mon.size] using up

theorem short_fold {u z:Nat}(p:Panel)(up:0 < u):
    0 < feeBundle p u z:=by
  have two:1 < (2:Nat)^jump p:=Nat.one_lt_pow (jump_pos p).ne' (by decide)
  by_cases h:z=0
  · rw [feeBundle,if_pos h];exact Nat.mul_pos (by omega) up
  · rw [feeBundle,if_neg h];exact Nat.pow_pos up

theorem residual_cap (p:Panel)(u z:Nat){v:Mon}(mem:v∈bundle p.dx p.dy u z):v.val.natAbs ≤ 2^jump p*u:=by
  have positive:0 < (2:Nat)^jump p:=Nat.two_pow_pos _
  by_cases h:z=0
  · simp only [bundle,h,ite_true,List.mem_singleton] at mem;subst v
    simpa [Mon.abs_eq,Mon.size,Int.natAbs_mul,diff_abs] using Nat.mul_le_mul_right u (Nat.sub_le (2^jump p) 1)
  · simp only [bundle,if_neg h,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · simpa [Mon.abs_eq,Mon.size] using Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide:0 < 2) (show p.dy ≤ jump p by dsimp only [jump];omega))
    · simpa [Mon.abs_eq,Mon.size] using Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide:0 < 2) (show p.dx ≤ jump p by dsimp only [jump];omega))
end CollatzLib.CycleShape.FiveRuns.Window
