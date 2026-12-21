import CollatzLib.LatticeBlocks
namespace CollatzLib.CycleShape
open Collatz

/-- Any actual trace fixes the initial residue modulo its total halving
power. Unlike an asymptotic parity argument this is an exact cancellation. -/
theorem same_trace_mod {n m k : ℕ} (hw : trace k n=trace k m) :
    n ≡ m [MOD 2^halves (trace k n)] := by
  let w:=trace k n
  let U:=2^halves w
  let V:=3^oddSteps w
  let C:=offset w
  have e1:=affine k n
  have e2:=affine k m
  rw [←hw] at e2
  change U*iterate k n=V*n+C at e1
  change U*iterate k m=V*m+C at e2
  have z1 : V*n+C ≡ 0 [MOD U] := Nat.modEq_zero_iff_dvd.mpr ⟨_,e1.symm⟩
  have z2 : V*m+C ≡ 0 [MOD U] := Nat.modEq_zero_iff_dvd.mpr ⟨_,e2.symm⟩
  have both:=z1.trans z2.symm
  have hc : U.Coprime V := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one (Nat.ModEq.add_right_cancel' C both)

theorem block_at_mod {n g ell : ℕ} (ret : iterate (g*ell) n=n) (i : ℕ) :
    iterate (i*ell) n=iterate (i%g*ell) n := by
  have e : i*ell=(i/g)*(g*ell)+(i%g)*ell := by
    rw [←Nat.mul_assoc,←Nat.add_mul,Nat.mul_comm (i/g) g,Nat.add_comm (g*(i/g)),Nat.mod_add_div]
  rw [e,iter_add,iterate_mul_period ret]

/-- The whole envelope at an equal-count block boundary is strictly shorter
than the two-block residue modulus, even if the number of blocks is unbounded. -/
theorem boundary_below_square {n g ell a b : ℕ} (hg : 0<g) (ret : iterate (g*ell) n=n)
    (hgap : 3^a<2^b)
    (shape : ∀ i<g, let w:=trace ell (iterate (i*ell) n); oddSteps w=a ∧ halves w=b) :
    ∀i, iterate (i*ell) n<(2^b)^2 := by
  let X i:=iterate (i*ell) n
  let U:=2^b
  let V:=3^a
  have ne : (Finset.range g).Nonempty := ⟨0,Finset.mem_range.mpr hg⟩
  obtain ⟨hi,hhi,top⟩:=Finset.exists_max_image (Finset.range g) X ne
  have hI:=Finset.mem_range.mp hhi
  have pred : ∃p<g,X (p+1)=X hi := by
    by_cases he : hi=0
    · subst hi;refine ⟨g-1,by omega,?_⟩
      dsimp [X];rw [show g-1+1=g by omega,ret,zero_mul];rfl
    · exact ⟨hi-1,by omega,by rw [show hi-1+1=hi by omega]⟩
  obtain ⟨p,hp,he⟩ := pred
  have h:=affine ell (X p)
  have en:=offset_envelope (trace ell (X p))
  obtain ⟨oa,ob⟩ := shape p hp
  change oddSteps (trace ell (X p))=a at oa
  change halves (trace ell (X p))=b at ob
  have exp : iterate ell (X p)=X (p+1) := by dsimp [X];rw [Nat.add_mul,one_mul,iter_add]
  rw [oa,ob,exp,he] at h
  rw [oa,ob] at en
  change U*X hi=V*X p+_ at h
  change 2*_+U≤U*V at en
  have topV:= Nat.mul_le_mul_left V (top p (Finset.mem_range.mpr hp))
  have hu : 0<U := Nat.two_pow_pos _
  have subeq : U=V+(U-V) := by dsimp [V,U];omega
  have hsmall : (U-V)*X hi ≤U*V := by
    have eq:=congrArg (fun z=>z*X hi) subeq
    simp only [Nat.add_mul] at eq
    omega
  have hg' : 0<U-V := Nat.sub_pos_of_lt hgap
  have mi:=Nat.le_mul_of_pos_left (X hi) hg'
  have strict : U*V<U^2 := by rw [pow_two];exact Nat.mul_lt_mul_of_pos_left hgap hu
  intro i
  rw [block_at_mod ret i]
  have bound:=top (i%g) (Finset.mem_range.mpr (Nat.mod_lt _ hg))
  change X (i%g)<U^2
  omega

/-- Along a primitive returning path partitioned into equal-count blocks,
an ordered pair of successive blocks names at most one location. -/
theorem pair_of_blocks_injective {n g ell a b : ℕ} (hn : 0<n) (hg : 0<g) (he : 0<ell)
    (ret : iterate (g*ell) n=n) (hf : ∀s, 0<s → s<g*ell → iterate s n≠n)
    (shape : ∀i<g, let w:=trace ell (iterate (i*ell) n); oddSteps w=a ∧ halves w=b)
    {i j : ℕ} (hi : i<g) (hj : j<g)
    (h1 : trace ell (iterate (i*ell) n)=trace ell (iterate (j*ell) n))
    (h2 : trace ell (iterate ((i+1)*ell) n)=trace ell (iterate ((j+1)*ell) n)) : i=j := by
  let X (t : ℕ):=iterate (t*ell) n
  let W (t : ℕ):=trace ell (X t)
  have both (t : ℕ) : trace (ell+ell) (X t)=W t++W (t+1) := by
    rw [trace_add]
    change _=W t++trace ell (iterate ((t+1)*ell) n)
    rw [Nat.add_mul,one_mul,iter_add]
  obtain ⟨ha,hb⟩:=block_counts shape
  have full:=pow_gap hn (Nat.mul_pos hg he) ret
  rw [ha,hb,pow_mul,pow_mul] at full
  have gap : 3^a<2^b := by
    by_contra! hh
    exact (not_lt_of_ge (Nat.pow_le_pow_left hh g)) full
  have ab t : oddSteps (W t)=a ∧ halves (W t)=b := by
    dsimp [W,X];rw [block_at_mod ret t];exact shape _ (Nat.mod_lt _ hg)
  have hh : trace (ell+ell) (X i)=trace (ell+ell) (X j) := by
    rw [both,both]
    change W i=W j at h1;change W (i+1)=W (j+1) at h2
    rw [h1,h2]
  have hr:=same_trace_mod hh
  rw [both,halves_append,(ab i).2,(ab (i+1)).2,pow_add,←pow_two] at hr
  have bd:=boundary_below_square hg ret gap shape
  change _%_=_%_ at hr
  rw [Nat.mod_eq_of_lt (bd i),Nat.mod_eq_of_lt (bd j)] at hr
  exact Nat.mul_right_cancel he (no_early_repetition ret hf (Nat.mul_lt_mul_of_pos_right hi he) (Nat.mul_lt_mul_of_pos_right hj he) hr)

/-- A primitive cycle using s same-count block types has at most s² blocks.
In particular any binary alphabet, with arbitrary words and arbitrary order,
permits at most four blocks. No extrapolation from a finite computation. -/
theorem square_block_alphabet_bound {n g ell a b : ℕ} (hn : 0<n) (hg : 0<g) (he : 0<ell)
    (ret : iterate (g*ell) n=n) (hf : ∀s, 0<s → s<g*ell → iterate s n≠n)
    (S : Finset (List Bool))
    (data : ∀i<g, let w:=trace ell (iterate (i*ell) n); w∈S ∧ oddSteps w=a ∧ halves w=b) :
    g≤S.card^2 := by
  let W (i : ℕ) := trace ell (iterate (i*ell) n)
  have mem (i) : W i∈S := by dsimp [W];rw [block_at_mod ret i];exact (data _ (Nat.mod_lt _ hg)).1
  let code (i : Fin g) : S×S := (⟨W i,mem _⟩,⟨W (i.val+1),mem _⟩)
  have inj : Function.Injective code := by
    intro i j eq
    apply Fin.ext
    exact pair_of_blocks_injective hn hg he ret hf (fun i hi => (data i hi).2) i.isLt j.isLt
      (congrArg (fun z : S×S => z.1.val) eq) (congrArg (fun z : S×S => z.2.val) eq)
  simpa [pow_two] using Fintype.card_le_of_injective code inj
end CollatzLib.CycleShape
