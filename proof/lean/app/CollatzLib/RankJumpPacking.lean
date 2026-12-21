import CollatzLib.RankVariation
namespace CollatzLib.CycleShape.RankCost
open Collatz
set_option maxHeartbeats 500000

def ForwardBound (A B:Nat)(d:Nat→Int):Prop:=∀i,d ((i+B)%A) ≤ d (i%A)+1

private theorem walk {A B:Nat}{d:Nat→Int}(fw:ForwardBound A B d)(r n:Nat):
    d ((r+n*B)%A) ≤ d (r%A)+(n:Int):=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Nat.succ_mul,←Nat.add_assoc];have v:=fw (r+n*B);push_cast;omega

private theorem edge_between (f:Nat→Int){a b:Nat}(le:a≤b)(rise:f a<f b):
    ∃k,a≤k ∧ k<b ∧ f k<f (k+1):=by
  by_contra! bad
  have fall (k:Nat)(ak:a≤k)(kb:k≤b):f k≤f a:=by
    induction k,ak using Nat.le_induction with
    | base=>rfl
    | succ k ak ih=>exact (bad _ ak (by omega)).trans (ih (by omega))
  exact (not_lt_of_ge (fall b le le_rfl)) rise

/-- A single stride gives an explicit bound on every upward jump of the
rank profile unless there are already P distinct upward edges. The
interleaving proof sees *only* one-sided chronological growth, not a
global physical width or bounded negative jumps. -/
theorem jump_packing {A B q:Nat}{d:Nat→Int}(ap:0< A)(fw:ForwardBound A B d)
    (dp:0< q*B%A)(few:(rises A d).card<A/(q*B%A))(r:Nat)(rr:r< A):
    d ((r+1)%A) ≤ d r+((A/(q*B%A)*q:Nat):Int):=by
  classical
  let δ:=q*B%A;let p:=A/δ;let c:=A%δ+1
  have dc:0< δ:=dp
  have ch:c≤δ:=Nat.mod_lt _ dc
  have cp:0< c:=by dsimp only [c];omega
  have ac: p*δ+c=A+1:=by
    have z:=Nat.div_add_mod' A δ;dsimp only [p,c];omega
  have pd:p*δ≤A:=Nat.div_mul_le_self A δ
  have stride (s k:Nat):d ((s+k*δ)%A) ≤ d (s%A)+((k*q:Nat):Int):=by
    have h:=walk fw s (k*q)
    have u:k*q*B=k*δ+A*(k*(q*B/A)):=by
      have z:=congrArg (k*·) (Nat.mod_add_div (q*B) A)
      change k*(δ+A*(q*B/A))=k*(q*B) at z
      nlinarith only [z]
    rwa [u,←Nat.add_assoc,Nat.add_mul_mod_self_left] at h
  by_contra! jump
  change d r+(p*q:Nat)<d ((r+1)%A) at jump
  let f:=fun k:Nat=>d ((r+k)%A)
  have occ(j:Fin p):∃k,j.val*δ≤k ∧ k<(j.val+1)*δ ∧ f k<f (k+1):=by
    have jp:=j.isLt
    have lo:=stride r j.val
    rw [Nat.mod_eq_of_lt rr] at lo
    have hi:=stride (r+j.val*δ+c) (p-j.val)
    have chk:(r+j.val*δ+c)+(p-j.val)*δ=r+1+A:=by
      have u:=congrArg (·*δ) (show p-j.val+j.val=p by omega)
      nlinarith only [u,ac]
    rw [chk,Nat.add_mod_right] at hi
    have sums:(p-j.val)*q+j.val*q=p*q:=by rw [←Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have bigger:f (j.val*δ)<f (j.val*δ+c):=by
      dsimp only [f];rw [←Nat.add_assoc]
      omega
    obtain ⟨k,l,h,v⟩:=edge_between f (by omega:j.val*δ≤j.val*δ+c) bigger
    exact ⟨k,l,by rw [Nat.succ_mul];omega,v⟩
  let w(j:Fin p):Nat:=(occ j).choose
  have prop(j:Fin p):j.val*δ≤w j ∧ w j<(j.val+1)*δ ∧ f (w j)<f (w j+1):=(occ j).choose_spec
  have sm(j:Fin p):w j< A:=(prop j).2.1.trans_le ((Nat.mul_le_mul_right δ j.isLt).trans pd)
  have member(j:Fin p):(r+w j)%A∈rises A d:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ ap),?_⟩
    have h:((r+w j)%A+1)%A=(r+(w j+1))%A:=by rw [Nat.mod_add_mod,Nat.add_assoc]
    rw [h];exact (prop j).2.2
  let F(j:Fin p):↥(rises A d):=⟨(r+w j)%A,member j⟩
  have inj:Function.Injective F:=by
    intro i j eq
    have same:r+w i≡r+w j [MOD A]:=congrArg Subtype.val eq
    have uv:=Nat.ModEq.add_left_cancel' r same
    change w i%A=w j%A at uv;rw [Nat.mod_eq_of_lt (sm i),Nat.mod_eq_of_lt (sm j)] at uv
    have vi:=prop i;have vj:=prop j
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · have z:(i.val+1)*δ ≤ j.val*δ:=Nat.mul_le_mul_right δ lt;omega
    · exact Fin.ext eq
    · have z:(j.val+1)*δ ≤ i.val*δ:=Nat.mul_le_mul_right δ gt;omega
  have large:=Fintype.card_le_of_injective F inj
  rw [Fintype.card_fin,Fintype.card_coe] at large
  exact (Nat.not_lt_of_ge large) few
end CollatzLib.CycleShape.RankCost
