import CollatzLib.RoofSection
import CollatzLib.RotationTowers
namespace CollatzLib.CycleShape.OddRoof
open Collatz ValuationDistance
noncomputable def exponentAt (x i:Nat):Nat:=hopExp (hopIter i x)
noncomputable def stateValue (x:Nat)(p:Point):Nat:=shortIter p.2 (hopIter p.1 x)

theorem exp_positive {x:Nat}(odd:x%2=1)(j:Nat):0<exponentAt x j:=hopExp_pos (hop_bridge j x odd).2.2.1

private theorem label_inside {n t:Nat}(odd:n%2=1)(tl:t<hopExp n):
    shortOdd (shortIter t n)=if t=0 then 1 else 0:=by
  by_cases z:t=0
  · simp [z,shortIter,shortOdd,odd]
  · have one:shortCount 1 n=1:=by simp [shortCount,shortOdd,odd]
    have lo:=shortCount_mono n (show 1≤t by omega);rw [one] at lo
    have hi:=shortCount_mono n (show t+1≤hopExp n by omega)
    rw [(short_hop n odd).2,(short_add t 1 n).2] at hi
    change shortCount t n+(shortOdd (shortIter t n)+0)≤1 at hi
    rw [if_neg z];omega

theorem value_step {a x:Nat}(back:hopIter a x=x)(odd:x%2=1){p:Point}(good:Good a (exponentAt x) p):
    stateValue x (step a (exponentAt x) p)=shortStep (stateValue x p):=by
  rcases p with ⟨i,t⟩
  have tl:t<exponentAt x i:=good.2
  let n:=hopIter i x
  have on:n%2=1:=(hop_bridge i x odd).2.2.1
  have act:shortIter (t+1) n=shortStep (shortIter t n):= (short_add t 1 n).1
  change stateValue x (if t+1<exponentAt x i then (i,t+1) else ((i+1)%a,0))=shortStep (shortIter t n)
  split_ifs with more
  · exact act
  · have ex:t+1=hopExp n:=by change t< hopExp n at tl;change ¬t+1<hopExp n at more;omega
    change hopIter ((i+1)%a) x=shortStep (shortIter t n)
    rw [odd_clock_wrap back,(hop_chain i 1 x).1,←act,ex,(short_hop n on).1];rfl

theorem actual_word {a x:Nat}(ap:0<a)(back:hopIter a x=x)(odd:x%2=1)(n:Nat){p:Point}(good:Good a (exponentAt x) p):
    roofWord a (exponentAt x) n p=windowWord n (stateValue x p):=by
  induction n generalizing p with
  | zero=>rfl
  | succ n ih=>
    have eq:=label_inside (hop_bridge p.1 x odd).2.2.1 (show p.2<hopExp (hopIter p.1 x) from good.2)
    change shortOdd (stateValue x p)=(if p.2=0 then 1 else 0) at eq
    rw [roofWord,windowWord,eq,ih (step_good ap (exp_positive odd) good),value_step back odd good]

theorem walk_value {a x:Nat}(ap:0<a)(back:hopIter a x=x)(odd:x%2=1)(j:Nat){p:Point}(good:Good a (exponentAt x) p):
    stateValue x (walk a (exponentAt x) j p)=shortIter j (stateValue x p):=by
  induction j generalizing p with
  | zero=>rfl
  | succ j ih=>rw [walk,ih (step_good ap (exp_positive odd) good),value_step back odd good];rfl

theorem orbit_word_in {a x:Nat}(ap:0<a)(back:hopIter a x=x)(odd:x%2=1)(t n:Nat):
    windowWord n (shortIter t x)∈binaryFactors a (exponentAt x) n:=by
  let p:Point:=(0,0)
  have g:Good a (exponentAt x) p:=⟨ap,exp_positive odd _⟩
  let q:=walk a (exponentAt x) t p
  have qq:=walk_good ap (exp_positive odd) t g
  have val:stateValue x q=shortIter t x:=walk_value ap back odd t g
  exact Finset.mem_image.mpr ⟨q,mem_site.mpr qq,(actual_word ap back odd n qq).trans (by rw [val])⟩

theorem actual_mass (a x:Nat): (∑i∈Finset.range a,exponentAt x i)=hopTime a x:=by
  induction a with
  | zero=>rfl
  | succ a ih=>rw [Finset.sum_range_succ,ih,(hop_chain a 1 x).2];simp only [hopTime,Nat.add_zero,exponentAt]

theorem actual_bad {a x:Nat}(back:hopIter a x=x)(k:Nat):(bad a k (exponentAt x)).card=oddHamming a x (hopIter k x):=by
  rw [true_marks back];congr 1
  ext j;simp only [bad,marks,exponentAt,Finset.mem_filter,odd_clock_wrap back]

def actualFactors (b n x:Nat):Finset (List Nat):=(Finset.range b).image (fun j=>windowWord n (shortIter j x))

/-- True shortcut factors of a cycle with a prescribed odd-clock shift.
The denominator in the additive intercept is the order of that *odd*
shift, not a shortcut-clock quantity. -/
theorem true_binary_capacity {a b x k:Nat}(ap:0<a)(odd:x%2=1)(back:hopIter a x=x)(time:hopTime a x=b)
    (kp:0<k)(ka:k<a)(n:Nat):
    (actualFactors b n x).card≤2*oddHamming a x (hopIter k x)*n+b/(a/a.gcd k)+1:=by
  have sub:actualFactors b n x⊆binaryFactors a (exponentAt x) n:=by
    intro w hw;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hw;exact orbit_word_in ap back odd j n
  have bound:=odd_roof_complexity ap kp ka (exponentAt x) (exp_positive odd) n
  rw [actual_bad back,actual_mass,time] at bound
  exact (Finset.card_le_card sub).trans bound
end CollatzLib.CycleShape.OddRoof
