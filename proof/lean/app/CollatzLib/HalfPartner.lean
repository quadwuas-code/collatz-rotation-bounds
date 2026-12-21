import CollatzLib.HammingRuns
import CollatzLib.ShortcutOddSet
namespace CollatzLib.CycleShape.RankCost
open Collatz

private theorem hamming_weight (t x y:ℕ):
    shortCount t x ≤ shortCount t y+parityHamming t x y:=by
  induction t generalizing x y with
  | zero=>simp [shortCount,parityHamming]
  | succ t ih=>
    have z:=ih (shortStep x) (shortStep y)
    have bit:shortOdd x ≤ 1:=by unfold shortOdd;split <;> omega
    simp only [shortCount,parityHamming];split <;> omega

private theorem submult (t x:ℕ):3^shortCount t x*x ≤ 2^t*shortIter t x:=by
  induction t generalizing x with
  | zero=>simp [shortCount,shortIter]
  | succ t ih=>
    have a:=Nat.mul_le_mul_left 2 (ih (shortStep x))
    have h:=Nat.mul_le_mul_left (3^shortCount t (shortStep x)) (show 3^shortOdd x*x ≤ 2*shortStep x by
      have z:=short_factor_one x;omega)
    rw [shortCount,pow_add,pow_succ];change _ ≤ 2^t*2*shortIter t (shortStep x)
    nlinarith only [a,h]

private theorem hamming_swap (t x y:Nat):parityHamming t x y=parityHamming t y x:=by
  induction t generalizing x y with
  | zero=>rfl
  | succ t ih=>simp only [parityHamming,ih (shortStep x) (shortStep y)];by_cases eq:shortOdd x=shortOdd y <;> simp [eq,eq_comm]
private theorem equal_weight {x B:Nat}(ret:shortIter B x=x)(k:Nat):
    shortCount B (shortIter k x)=shortCount B x:=by
  have eq:=congrArg (fun j=>shortCount j x) (Nat.add_comm k B)
  change shortCount (k+B) x=shortCount (B+k) x at eq
  rw [(short_add k B x).2,(short_add B k x).2,ret] at eq;omega

/-- A near copy at an arbitrary lag cannot be hidden at a vastly greater
height: over one turn all differences between two k-window odd counts are
paid for by parity disagreements under that very shift. -/
theorem half_partner_height {B k x:ℕ}(xp:0< x)(bp:0< B)(ret:shortIter B x=x)
    (kb:k ≤ B)(near:2^B ≤ 2*3^shortCount B x):
    shortIter k x ≤ 2*3^(parityHamming B x (shortIter k x)/2)*x:=by
  let y:=shortIter k x;let D:=parityHamming B x y
  obtain ⟨i,ii,great⟩:=Finset.exists_max_image (Finset.range B) (fun j=>shortIter j x) ⟨0,Finset.mem_range.mpr bp⟩
  let z:=shortIter i x
  have zp:0< z:=xp.trans_le (great 0 (Finset.mem_range.mpr bp))
  have iz:=Finset.mem_range.mp ii
  have zi:shortIter k z ≤ z:=by
    have u:=great ((i+k)%B) (Finset.mem_range.mpr (Nat.mod_lt _ bp))
    rw [short_wrapped ret,(short_add i k x).1] at u;exact u
  have mult:3^shortCount k z ≤ 2^k:=(Nat.mul_le_mul_right_iff zp).mp
    ((submult k z).trans (Nat.mul_le_mul_left _ zi))
  have hp:shortCount k x ≤ shortCount k z+D/2:=by
    have com:=congrArg (fun t=>shortCount t x) (Nat.add_comm k i)
    change shortCount (k+i) x=shortCount (i+k) x at com
    rw [(short_add k i x).2,(short_add i k x).2] at com
    have left:=hamming_weight i x y
    have right:=hamming_weight (B-i) (shortIter i y) (shortIter i x)
    rw [hamming_swap (B-i) (shortIter i y) (shortIter i x)] at right
    have cp:shortCount B y=shortCount B x:=equal_weight ret k
    have wx:=(short_add i (B-i) x).2;have wy:=(short_add i (B-i) y).2
    have strip:=parityHamming_append i (B-i) x y
    rw [Nat.add_sub_of_le iz.le] at wx wy strip
    change D=_ at strip
    change shortCount k x+shortCount i y=shortCount i x+shortCount k z at com
    omega
  have mh:3^shortCount k x ≤ 2^k*3^(D/2):=by
    have h:=Nat.pow_le_pow_right (by decide:0<3) hp
    rw [pow_add] at h;exact h.trans (Nat.mul_le_mul_right _ mult)
  let c:=shortCount (B-k) y;let a:=shortCount B x
  have ct:shortCount k x+c=a:=by
    have u:=(short_add k (B-k) x).2;rw [Nat.add_sub_of_le kb] at u;exact u.symm
  have complement:3^c*y ≤ 2^(B-k)*x:=by
    have u:=submult (B-k) y
    dsimp only [y] at u;rw [←(short_add k (B-k) x).1,Nat.add_sub_of_le kb,ret] at u;exact u
  have ar:=Nat.mul_le_mul complement mh
  have powid:2^k*2^(B-k)=2^B:=by rw [←pow_add,Nat.add_sub_of_le kb]
  have gapid:3^(shortCount k x)*3^c=3^a:=by rw [←pow_add,ct]
  have s:3^a*y ≤ 2^B*3^(D/2)*x:=by
    rw [←powid,←gapid];nlinarith only [ar]
  have high:=Nat.mul_le_mul_right (3^(D/2)*x) near
  apply (Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide:0<3) (n:=a))).mp
  change 2^B ≤ 2*3^a at near
  nlinarith only [s,high]

end CollatzLib.CycleShape.RankCost
