import CollatzLib.SingletonBasin
namespace CollatzLib.CycleShape
open Collatz

/-- Verified eight-letter affine look-up table; two 13-bit fields hold
the exact constant and multiplier for every binary starting cylinder. -/
def octetData : ℕ:=362480158347131104380116909694647773587681681630796605016641062943315670704048699549764404124507987198719341141104881966267053496345468365439433331029820148763399971357420595504684286644959294430231174503575906928735540828019610715594357320928853971346107846996257957804959307330034564479929268699186347714685883842971953132266648899238467204914836936109618183414383277144495862788421433084710291473977889863618756494070741892035182350375448116641399768892721295505881835736358872633500667970821911668187121408380526960563744136035815808952910238526493387883627575520753071382958793813531339265208577706816523772687813212078065440552176949878293764478049609319255223425454349947370239560434239051125654212130130709627706865146967141513174756466405677567200006428855679247276448283145972148074486638198645949500953583163024652853856953255119845491710585215638928752713326632177777522685997845314546056268605120395087793968336143235228181360846397704293430586844879753552110450059434933411478405299198796731172249569600770858865873789694807472405069051730609369289602823916781944954042575679208069373578539788152825760203436018270023767493984042755856801467116848128498695809794317827201899447036455505450954598491956675529856401373081240057973929410634394350866827333009554973836888057102150548533985663933565418096837683274252276995477223347461673038423757540170383891413978583690574042765086964058314557220861510539475081921833659054896087678679935504464767575155941170079126655104048778288836909330680269626792946350891823136664249764879108959449451608110750231345131461776043179973802423018068669036092516601685317795426211976139665438880883409883026273522457024502341223777642520886103517629153986395558539802564829795619132805163929014510572998976920010140251302314370900888971261935511984452699219080371841568575388372608190805688361248758147431086967840722633753733961506127601334949805897734571057992590235299439968357146104999747494543751742940669315027870554151326046662279949306453249553866752
def octetWord (r : ℕ) := octetData >>> (26*r)
def jump8 (n : ℕ) := let v:=octetWord (n%256); v%8192+(v/8192%8192)*(n/256)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
private theorem octet_cert : ∀r : Fin 256,
    (octetWord r.val)%8192=shortIter 8 r.val ∧
    (octetWord r.val)/8192%8192=3^shortCount 8 r.val := by decide

theorem jump8_sound (n : ℕ) : shortIter 8 n=jump8 n := by
  have eq:=Nat.mod_add_div n 256
  have step:=(short_shift 8 (n%256) (n/256)).2
  change shortIter 8 (n%256+256*(n/256))=shortIter 8 (n%256)+3^shortCount 8 (n%256)*(n/256) at step
  rw [eq] at step
  obtain ⟨y,p⟩:=octet_cert ⟨n%256,Nat.mod_lt _ (by decide)⟩
  unfold jump8;dsimp only;rw [y,p];exact step
def octetDrop : ℕ→ℕ→ℕ→Bool
  | 0,r,y => decide (y<r)
  | f+1,r,y => if y<r then true else octetDrop f r (jump8 y)

theorem octetDrop_sound {f r y : ℕ} (ok : octetDrop f r y=true) :
    ∃j,shortIter j y<r := by
  induction f generalizing y with
  | zero => exact ⟨0,of_decide_eq_true ok⟩
  | succ f ih =>
    rw [octetDrop] at ok
    split at ok
    · exact ⟨0,by assumption⟩
    · obtain ⟨j,small⟩:=ih ok;exact ⟨8+j,by rw [(short_add ..).1,jump8_sound];exact small⟩
def octetBasin (X F : ℕ) : ℕ→ℕ→ℕ→ℕ→ℕ→Bool
  | 0,_,_,_,_ => false
  | fuel+1,r,m,y,p =>
    if X≤r then true
    else if X≤m ∧ r<2 then true
    else if y<r ∧ (p≤m ∨ X≤r+m) then true
    else if r<2 ∧ y+p<r+m ∧ p≤m then true
    else if X≤r+m then decide (r<2) || octetDrop F r y
    else octetBasin X F fuel r (2*m) (shortStep y) (3^shortOdd y*p) &&
      octetBasin X F fuel (r+m) (2*m) (shortStep (y+p)) (3^shortOdd (y+p)*p)

theorem octetBasin_sound {X F fuel r m y p : ℕ} (ok : octetBasin X F fuel r m y p=true)
    (t : ℕ) (aff : ∀q,shortIter t (r+m*q)=y+p*q) :
    ∀q,2≤r+m*q → r+m*q<X → ∃j,shortIter j (r+m*q)<r+m*q := by
  induction fuel generalizing r m y p t with
  | zero => contradiction
  | succ f ih =>
    rw [octetBasin] at ok
    split at ok
    · intro q _ hi;have a:=Nat.le_add_right r (m*q);omega
    split at ok
    · rename_i stop;intro q lo hi
      cases q with
      | zero => simp at lo;omega
      | succ q => rw [Nat.mul_succ] at hi;omega
    split at ok
    · rename_i stop;intro q _ hi
      refine ⟨t,?_⟩;rw [aff]
      rcases stop.2 with le|cut
      · exact Nat.add_lt_add_of_lt_of_le stop.1 (Nat.mul_le_mul_right q le)
      · cases q with
        | zero => simpa using stop.1
        | succ q => rw [Nat.mul_succ] at hi;omega
    split at ok
    · rename_i stop;intro q lo _
      refine ⟨t,?_⟩;rw [aff]
      cases q with
      | zero => simp at lo;omega
      | succ q =>
        have low:=Nat.mul_le_mul_right q stop.2.2
        have base:=stop.2.1
        rw [Nat.mul_succ,Nat.mul_succ];omega
    split at ok
    · rename_i singleton
      intro q lo hi
      cases q with
      | succ q => rw [Nat.mul_succ] at hi;omega
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero] at lo hi ⊢
        have notSmall : ¬r<2:=by omega
        simp only [notSmall,decide_false,Bool.false_or] at ok
        obtain ⟨s,drop⟩:=octetDrop_sound ok
        refine ⟨t+s,?_⟩;rw [(short_add ..).1]
        have at0:=aff 0
        simp only [Nat.mul_zero,Nat.add_zero] at at0
        rwa [at0]
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp ok
    have child (i q : ℕ) : shortIter (t+1) (r+i*m+(2*m)*q)=
        shortStep (y+i*p)+(3^shortOdd (y+i*p)*p)*q := by
      rw [(short_add ..).1,show r+i*m+(2*m)*q=r+m*(i+2*q) by ring,aff,
        show y+p*(i+2*q)=y+i*p+2^1*(p*q) by ring,(short_shift 1 (y+i*p) (p*q)).2]
      simp only [shortCount,shortIter,add_zero];ring
    intro q lo hi
    by_cases even : q%2=0
    · have e : q=2*(q/2):=by omega
      have eq:r+m*q=r+(2*m)*(q/2) := by nlinarith only [congrArg (fun z=>m*z) e]
      rw [eq] at lo hi ⊢
      exact ih left (t+1) (fun j=>by simpa using child 0 j) (q/2) lo hi
    · have e : q=1+2*(q/2):=by omega
      have eq:r+m*q=(r+m)+(2*m)*(q/2) := by nlinarith only [congrArg (fun z=>m*z) e]
      rw [eq] at lo hi ⊢
      exact ih right (t+1) (fun j=>by simpa using child 1 j) (q/2) lo hi

theorem octetBasin_basin {X F fuel : ℕ} (ok : octetBasin X F fuel 0 1 0 1=true) :
    ∀n,0<n → n<X → ∃k,iterate k n=1 := by
  have cert:=octetBasin_sound ok 0 (by intro q;simp [shortIter])
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hp low
    by_cases one:n=1
    · exact ⟨0,one⟩
    · obtain ⟨j,drop⟩ : ∃j,shortIter j n<n := by
        have e:=cert n (by simp;omega) (by simpa using low);simpa using e
      obtain ⟨i,eq⟩:=short_is_raw j n
      rw [←eq] at drop
      obtain ⟨k,h⟩:=ih _ drop (iter_pos i hp) (by omega)
      exact ⟨i+k,by rw [iter_add,h]⟩

end CollatzLib.CycleShape
