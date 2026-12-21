import CollatzLib.FiveRunHeight
import CollatzLib.OddMismatchMass
namespace CollatzLib.CycleShape.FiveRuns
open Collatz TurnSpread RankRate ValuationDistance
/-- Different full-cycle dates on a primitive positive odd orbit cannot
represent the same endpoint, independently of which reference vertex is used. -/
theorem injective_dates {a x i j:Nat}(odd:x%2=1)(ret:hopIter a x=x)
    (first:∀ r, 0 < r → r < a → hopIter r x≠x)(ia:i<a)(ja:j<a)
    (eq:hopIter i x=hopIter j x):i=j:=by
  have notBefore {u v:Nat}(uv:u<v)(va:v<a)(e:hopIter u x=hopIter v x):False:=by
    have q:=congrArg (hopIter (a-v)) e
    rw [←(hop_chain u (a-v) x).1,←(hop_chain v (a-v) x).1,Nat.add_sub_of_le va.le,ret] at q
    exact first _ (by omega) (by omega) q
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim (notBefore l ja eq)
  · exact l
  · exact False.elim (notBefore l ia eq.symm)

/-- If a reference vertex on the first track is visited earlier on the
panel clock than its visit on the shifted track, these dates determine
the EXACT shift (not two independent minimum locations). -/
theorem shift_from_visits {a x k u v:Nat}(odd:x%2=1)(ret:hopIter a x=x)
    (first:∀ r, 0 < r → r < a → hopIter r x≠x)(kp:0<k)(ka:k<a)(uv:u<v)(va:v<a)
    (seen:hopIter u x=hopIter v (hopIter k x)):
    k+v=a+u:=by
  have ap:=kp.trans ka
  have e:hopIter u x=hopIter ((k+v)%a) x:=by rw [odd_clock_wrap ret,(hop_chain ..).1];exact seen
  have eq:=injective_dates odd ret first (uv.trans va) (Nat.mod_lt _ ap) e
  have large:a≤k+v:=by
    by_contra! bad;rw [Nat.mod_eq_of_lt bad] at eq;omega
  have small:k+v-a<a:=by omega
  have md:(k+v)%a=k+v-a:=by rw [Nat.mod_eq_sub_mod large,Nat.mod_eq_of_lt small]
  omega

def arc (a u v:Nat):Nat:=if u≤v then v-u else a-u+v
theorem arc_reaches {a x u v:Nat}(ret:hopIter a x=x)(ua:u<a)(va:v<a):
    arc a u v≤a ∧ hopIter (arc a u v) (hopIter u x)=hopIter v x:=by
  dsimp only [arc];split_ifs with h
  · exact ⟨by omega,by rw [←(hop_chain ..).1,Nat.add_sub_of_le h]⟩
  · refine ⟨by omega,?_⟩
    rw [(hop_chain ..).1,←(hop_chain u (a-u) x).1,Nat.add_sub_of_le ua.le,ret]

/-- A single angular rise ceiling connects ANY pair of physical stage
dates, including dates on different shifted tracks. -/
theorem cross_rise {a b x u v:Nat}(odd:x%2=1)(ret:hopIter a x=x)(time:hopTime a x=b)
    (near:2^b≤2*3^a)(ua:u<a)(va:v<a):
    height (hopIter v x)≤height (hopIter u x)+(alpha-1)*(arc a u v)+1:=by
  let y:=hopIter u x;let t:=arc a u v
  have rot:=rotated_return_time ret u
  have ry:hopIter a y=y:=rot.1
  have ct:hopTime a y=b:=rot.2.trans time
  have oy:y%2=1:=(hop_bridge u x odd).2.2.1
  obtain ⟨small,there⟩:=arc_reaches ret ua va
  have nr:2^hopTime a y≤2*3^a:=by rw [ct];exact near
  have strip:= (prefix_log_strip oy ry nr small).2
  have ht:=clock_length (oddWord t y)
  rw [oddWord_length,oddWord_clock _ _ oy] at ht
  have hreal:(t:ℝ)≤hopTime t y:=by exact_mod_cast ht
  change height (hopIter t y)≤height y+alpha*t-hopTime t y+1 at strip
  change hopIter t y=hopIter v x at there
  change height (hopIter v x)≤height y+(alpha-1)*t+1
  rw [←there];linarith only [strip,hreal]
end CollatzLib.CycleShape.FiveRuns
