import CollatzLib.LatticeBlocks
namespace CollatzLib.CycleShape.TurnSpread
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

/-- At a trough, the incoming and outgoing prices differ by at least
(p+q) times the stride, regardless of how small the global gap q−p is. -/
theorem trough {p q a x z L H M:Nat}(left:x+M≤a)(right:x+M≤z)
    (incoming:p*a+L≤q*x)(outgoing:q*z≤p*x+H):
    L+(q+p)*M≤H:=by
  have A:=Nat.mul_le_mul_left p left
  have B:=Nat.mul_le_mul_left q right
  nlinarith only [A,B,incoming,outgoing]

/-- A primitive integer period on a common lattice must pay for the
upward and downward edges incident to its minimum. No smoothness or
boundedness of p,q, g, or the absolute intercepts is assumed. -/
theorem strided_turn {p q g L H M:Nat}(g2:1<g)(X:Nat→Nat)(per:X g=X 0)
    (inj:∀i<g,∀j<g,X i=X j→i=j)
    (lat:∀i<g,∀j<g,X i ≡ X j [MOD M])
    (step:∀i<g,p*X i+L≤q*X (i+1) ∧ q*X (i+1)≤p*X i+H):
    L+(q+p)*M≤H:=by
  obtain ⟨c,mem,least⟩:=Finset.exists_min_image (Finset.range g) X ⟨0,Finset.mem_range.mpr (by omega)⟩
  have cg:=Finset.mem_range.mp mem
  have far (i:Nat)(ig:i<g)(off:i≠c):X c+M≤X i:=by
    have l:=least i (Finset.mem_range.mpr ig)
    have ne:X c≠X i:=by intro eq;exact off (inj c cg i ig eq).symm
    have div:= (Nat.modEq_iff_dvd' l).mp (lat c cg i ig)
    have val:=Nat.le_of_dvd (by omega:0<X i-X c) div
    omega
  let j:=if c=0 then g-1 else c-1
  let k:=if c+1=g then 0 else c+1
  have jj:j<g ∧ j≠c ∧ X (j+1)=X c:=by
    dsimp only [j];split <;> rename_i h
    · subst c;exact ⟨by omega,by omega,by rwa [show g-1+1=g by omega]⟩
    · exact ⟨by omega,by omega,by rw [show c-1+1=c by omega]⟩
  have kk:k<g ∧ k≠c ∧ X (c+1)=X k:=by
    dsimp only [k];split <;> rename_i h
    · exact ⟨by omega,by omega,by rwa [h]⟩
    · exact ⟨by omega,by omega,rfl⟩
  have A: p*X j+L≤q*X c:=by rw [←jj.2.2];exact (step j jj.1).1
  have B: q*X k≤p*X c+H:=by rw [←kk.2.2];exact (step c cg).2
  exact trough (far j jj.1 jj.2.1) (far k kk.1 kk.2.1) A B

/-- All intercepts may vary, provided that after removal of their
common coprime factor the spread is less than one block scale p+q.
This is independent of the near-resonant difference q−p. -/
theorem spread_after_cancellation {p q g K C W:Nat}(g2:1<g)(qp:p≤q)(kp:0<K)(cop:(q^g-p^g).Coprime K)
    (X T:Nat→Nat)(ret:∀i,X (i+g)=X i)(step:∀i,q*X (i+1)=p*X i+T i)
    (inj:∀i<g,∀j<g,X i=X j→i=j)(range_:∀i,∃w≤W,T i=C+K*w):q+p≤W:=by
  have mod_:∀i,T i ≡ C [MOD K]:=by
    intro i;obtain ⟨w,_,eq⟩:=range_ i;rw [eq];simp [Nat.ModEq]
  have lat:=boundaries_congruent qp cop X T ret step mod_
  have bound:=strided_turn (p:=p) (q:=q) (M:=K) (L:=C) (H:=C+K*W) g2 X (by simpa using ret 0) inj
    (fun i _ j _=>lat i j) (by
      intro i _;obtain ⟨w,cap,eq⟩:=range_ i
      rw [step,eq];have lim:=Nat.mul_le_mul_left K cap;omega)
  have z:(q+p)*K≤W*K:=by rw [Nat.mul_comm W K];omega
  exact (Nat.mul_le_mul_right_iff kp).mp z

/-- Varying just one internal checkpoint of an A-odd/B-halving word
changes only a term 3^f·2^s in the affine intercept. Its exponent is
at most B. No periodic mixing of ANY choices at that checkpoint, even
arbitrarily large, can give distinct primitive block starts. -/
theorem one_clock_slot {A B f g C:Nat}(ap:0<A)(bp:0<B)(g2:1<g)(gap:3^A<2^B)
    (X T pos:Nat→Nat)(ret:∀i,X (i+g)=X i)(step:∀i,2^B*X (i+1)=3^A*X i+T i)
    (inj:∀i<g,∀j<g,X i=X j→i=j)(cap:∀i,pos i≤B)(prices:∀i,T i=C+3^f*2^(pos i)):False:=by
  have gg:0<g:=by omega
  have big:3^(A*g)<2^(B*g):=by rw [Nat.pow_mul,Nat.pow_mul];exact Nat.pow_lt_pow_left gap (by omega)
  have cop0:((2^B)^g-(3^A)^g).Coprime (3^f):=by
    rw [←Nat.pow_mul,←Nat.pow_mul]
    exact (gap_coprime (Nat.mul_pos ap gg) (Nat.mul_pos bp gg) big).2.pow_right f
  have no:=spread_after_cancellation (p:=3^A) (q:=2^B) (W:=2^B) g2 gap.le (Nat.pow_pos (by decide) :0<(3:Nat)^f)
    cop0 X T ret step inj (fun i=>⟨2^(pos i),Nat.pow_le_pow_right (by decide) (cap i),prices i⟩)
  have z:0<(3:Nat)^A:=Nat.pow_pos (by decide)
  omega
end CollatzLib.CycleShape.TurnSpread
