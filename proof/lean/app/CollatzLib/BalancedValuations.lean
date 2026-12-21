import CollatzLib.OddRotationTradeoff
namespace CollatzLib.CycleShape.ValuationDistance
open Collatz RankRate

noncomputable def larger:Nat→Nat→Nat→Nat
  | 0, _, _ => 0
  | n+1,x,y => (if hopExp x<hopExp y then 1 else 0)+larger n (hop x) (hop y)

private theorem oriented_id (n x y:Nat):
    larger n x y+larger n y x=oddHamming n x y ∧
    mass n x y+hopTime n x=mass n y x+hopTime n y:=by
  induction n generalizing x y with
  | zero=>exact ⟨rfl,rfl⟩
  | succ n ih=>
    obtain ⟨c,m⟩:=ih (hop x) (hop y)
    simp only [larger,oddHamming,mass,hopTime]
    split_ifs <;> omega

private theorem direct_mass {n x y E:Nat}
    (jump:∀i,i<n→hopExp (hopIter i y)≤hopExp (hopIter i x)+E):
    mass n x y≤larger n x y*E:=by
  induction n generalizing x y with
  | zero=>simp [mass,larger]
  | succ n ih=>
    have h:=jump 0 (by omega);change hopExp y≤hopExp x+E at h
    have q:=ih (x:=hop x) (y:=hop y) (fun j jb=>jump (j+1) (by omega))
    rw [mass,larger];split_ifs with yes
    · rw [Nat.add_mul,Nat.one_mul];omega
    · rw [Nat.zero_add];omega

/-- Positive and negative discrepancies have equal total on a full
rotation; at least one direction occupies at most floor(s/2) positions. -/
theorem balanced_cap {a x E:Nat}(back:hopIter a x=x)(k:Nat)
    (jump:∀i,i<a→Nat.dist (hopExp (hopIter i x)) (hopExp (hopIter i (hopIter k x)))≤E):
    let y:=hopIter k x;mass a x y≤(oddHamming a x y/2)*E:=by
  let y:=hopIter k x;let s:=oddHamming a x y
  have both (i:Nat)(ia:i<a):
      hopExp (hopIter i y)≤hopExp (hopIter i x)+E ∧ hopExp (hopIter i x)≤hopExp (hopIter i y)+E:=by
    have e:=jump i ia;change Nat.dist (hopExp (hopIter i x)) (hopExp (hopIter i y))≤E at e
    unfold Nat.dist at e;omega
  have p:=direct_mass (fun j (jl:j<a)=>(both j jl).1)
  have q:=direct_mass (fun j (jl:j<a)=>(both j jl).2)
  obtain ⟨c,m⟩:=oriented_id a x y
  have r:=congrArg (fun j=>hopTime j x) (Nat.add_comm a k)
  change hopTime (a+k) x=hopTime (k+a) x at r
  rw [(hop_chain a k x).2,(hop_chain k a x).2,back] at r
  change hopTime a x+hopTime k x=hopTime k x+hopTime a y at r
  have e:mass a x y=mass a y x:=by omega
  change mass a x y≤(oddHamming a x y/2)*E
  by_cases l:larger a x y≤oddHamming a x y/2
  · exact p.trans (Nat.mul_le_mul_right _ l)
  · rw [e];exact q.trans (Nat.mul_le_mul_right _ (by omega))

theorem balanced_tradeoff {A:Nat}(w:RowReturn A)(odd:w.n%2=1)(minimum:∀j,w.n ≤ iterate j w.n)
    {k E:Nat}(kp:0<k)(ka:k<A*w.g)
    (jump:∀i,i<A*w.g→Nat.dist (hopExp (hopIter i w.n)) (hopExp (hopIter i (hopIter k w.n)))≤E):
    let a:=A*w.g;let s:=oddHamming a w.n (hopIter k w.n)
    (alpha-1)*(a:ℝ) ≤ (alpha^(s+1)-1)*(157*((a.log2:ℝ)+1)+633+(↑(s/2):ℝ)*E):=by
  let a:=A*w.g;let y:=hopIter k w.n;let s:=oddHamming a w.n y
  have oa:oddSteps (trace w.k w.n)=a:=w.odd
  have ret:=(first_raw_hops odd w.hk w.ret w.first).2.1
  rw [oa] at ret
  have u:=balanced_cap ret k jump
  have m:(mass a w.n y:ℝ)≤(↑(s/2):ℝ)*E:=by exact_mod_cast u
  dsimp only;apply (odd_rotation_tradeoff w odd minimum kp ka).trans
  exact mul_le_mul_of_nonneg_left (by linarith only [m]) (sub_nonneg.mpr (one_le_pow₀ (by linarith [alpha_laws.1])))
end CollatzLib.CycleShape.ValuationDistance
