import CollatzLib.CensusStep
import CollatzLib.WeightedTail
namespace CollatzLib.CycleShape
open Collatz

def HopClosed (S : Finset ℕ) := ∀n∈S,∀r,hopIter r n∈S

private theorem oddValues_contains {k n : ℕ} (i : ℕ) (ik:i<k) (odd : iterate i n%2=1) :
    iterate i n∈oddValues k n := by
  induction k generalizing i n with
  | zero => omega
  | succ k ih =>
    by_cases even:n%2=0
    · cases i with
      | zero => change n%2=1 at odd;omega
      | succ i => simpa [oddValues,even,iterate] using ih i (by omega) odd
    · rw [oddValues,if_neg even]
      cases i with
      | zero => exact List.mem_cons_self
      | succ i => exact List.mem_cons_of_mem _ (ih i (by omega) odd)

theorem newOdd_closed_cover (S : Finset ℕ) (ns : ∀n∈S,NewOdd n) :
    ∃T : Finset ℕ,S⊆T ∧ HopClosed T ∧ ∀z∈T,NewOdd z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [HopClosed],by simp⟩
  | @insert x S nx ih =>
    obtain ⟨T,sub,cl,old⟩:=ih (fun n hn=>ns n (Finset.mem_insert_of_mem hn))
    obtain ⟨ox,non,k,kp,ret⟩:=ns x (Finset.mem_insert_self _ _)
    let Z:=(oddValues k x).toFinset
    have path (j : ℕ) (o:iterate j x%2=1) : iterate j x∈Z := by
      have split : j/k*k+j%k=j := by rw [Nat.mul_comm (j/k),Nat.add_comm,Nat.mod_add_div]
      have eq:=iter_add (j/k*k) (j%k) x;rw [split,iterate_mul_period ret] at eq
      rw [eq];exact List.mem_toFinset.mpr (oddValues_contains (j%k) (Nat.mod_lt _ kp) (eq ▸ o))
    have zc : HopClosed Z := by
      intro n hn r
      obtain ⟨i,_,eq,odd⟩:=oddValues_mem (List.mem_toFinset.mp hn)
      obtain ⟨j,raw⟩:=short_is_raw (hopTime r n) n
      obtain ⟨br,_,od,_⟩:=hop_bridge r n odd
      have e:iterate (i+j) x=hopIter r n := by rw [iter_add,eq,raw,br]
      exact e ▸ path (i+j) (by rw [e];exact od)
    have zn (z : ℕ) (hz:z∈Z) : NewOdd z := by
      obtain ⟨i,_,eq,odd⟩:=oddValues_mem (List.mem_toFinset.mp hz)
      have zr:iterate k z=z := by rw [←eq,←iter_add,Nat.add_comm,iter_add,ret]
      exact ⟨odd,fun st=>non (standard_of_eventual kp ret (by rw [eq];exact st : Standard (iterate i x))),k,kp,zr⟩
    refine ⟨Z∪T,?_,?_,?_⟩
    · intro n hn;rcases Finset.mem_insert.mp hn with rfl|hn
      · exact Finset.mem_union_left _ (path 0 ox)
      · exact Finset.mem_union_right _ (sub hn)
    · intro n hn r;rcases Finset.mem_union.mp hn with a|a
      · exact Finset.mem_union_left _ (zc n a r)
      · exact Finset.mem_union_right _ (cl n a r)
    · intro n hn;rcases Finset.mem_union.mp hn with a|a
      · exact zn n a
      · exact old n a

noncomputable def shellRate:ℝ:=65536/84375

private theorem reduced_height (r : ℕ) (big:27≤r) : 4*243^r≤256^r := by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le big
  rw [pow_add,pow_add]
  have v:=Nat.pow_le_pow_left (by decide : 243≤256) j
  exact (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul (by decide : 4*243^27≤256^27) v)

theorem invariant_shell_count (S : Finset ℕ) (ns:∀n∈S,NewOdd n) (cl:HopClosed S)
    (r j : ℕ) (large:27≤r) :
    (S.filter (fun n=>2^(8*r+j)≤n ∧ n<2^(8*r+j+1))).card≤2^(j+1)*shapeWordTail r := by
  classical
  let U:=2^(8*r)
  let V:=3^(5*r)
  let W:=2^(5*r)
  let Y:=2^(8*r+j)
  let X:=2^(8*r+j+1)
  let Q:=2^(j+1)
  have addT:8*r-1+1=8*r:=by omega
  have xy:X=2*Y:=by dsimp [X,Y];rw [pow_succ];ring
  have uq : X=U*Q:=by dsimp [X,U,Q];rw [Nat.add_assoc,pow_add]
  have uy:U≤Y:=Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have s : 4*V≤U := by dsimp [V,U];rw [pow_mul,pow_mul];exact reduced_height r large
  have w1 : 1≤W:=Nat.one_le_pow _ _ (by decide)
  have ht : W*V*X+V*U≤W*U*Y := by
    have x2:=Nat.mul_le_mul_left V uy
    have x3:=Nat.mul_le_mul_left (V*Y) w1
    have x4:=Nat.mul_le_mul_right (W*Y) s
    rw [xy];nlinarith only [x2,x3,x4,Nat.zero_le (W*Y*V)]
  let P:=S.filter (fun n=>n<X)
  let L:=S.filter (fun n=>n<Y)
  let B:=S.filter (fun n=>Y≤n ∧ n<X)
  have src (n : ℕ) (hn:n∈P) : n<X ∧ NewOdd n := ⟨(Finset.mem_filter.mp hn).2,ns n (Finset.mem_filter.mp hn).1⟩
  obtain ⟨I,small,count⟩:=census_extract (t:=8*r-1) (d:=5*r) (Q:=Q)
    (by rw [addT];exact uq.le : X≤2^(8*r-1+1)*Q)
    (by rw [addT];exact ht) P src
  have inc : I⊆L := by
    intro z hz;obtain ⟨low,_,n,hn,eq⟩:=small z hz
    exact Finset.mem_filter.mpr ⟨eq ▸ cl n (Finset.mem_filter.mp hn).1 (5*r),low⟩
  have good:=Finset.card_le_card inc
  have part:L.card+B.card=P.card := by
    have e:=Finset.card_filter_add_card_filter_not (s:=P) (fun n=>n<Y)
    have yy:Y≤X:=by rw [xy];omega
    have l_eq:P.filter (fun n=>n<Y)=L:=by ext n;simp [P,L];omega
    have b_eq:P.filter (fun n=>¬n<Y)=B:=by
      ext n;simp only [P,B,Finset.mem_filter,not_lt];tauto
    rwa [l_eq,b_eq] at e
  have better:=Nat.mul_le_mul_right (badWordCount (8*r-1) (5*r)) (Nat.sub_le Q (Q/3))
  change B.card≤Q*badWordCount (8*r-1) (5*r);omega
end CollatzLib.CycleShape
