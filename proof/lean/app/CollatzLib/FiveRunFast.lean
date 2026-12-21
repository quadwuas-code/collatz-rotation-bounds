import CollatzLib.FiveRunRows
namespace CollatzLib.CycleShape.FiveRuns
/-- Indexed form of the *same* row table, to avoid rebuilding its long
list at every coordinate of every exact certificate. -/
def rowAt (s:Pattern)(i:Nat):Form:=
  if i<28 then u i
  else if i<35 then
    match i-28 with
    | 0=>lap-scale 1048576 gap
    | 1=>E 0+gap-phase s 0 0
    | 2=>E s.tau+gap-phase s 1 s.tau
    | 3=>phase s 0 0-phase s 0 5
    | 4=>phase s 0 5-phase s 0 0+gap
    | 5=>phase s 1 0-phase s 1 5
    | _=>phase s 1 5-phase s 1 0+gap
  else if i<55 then
    let j:=(i-35)/4
    match (i-35)%4 with
    | 0=>scale 12 (R j)-scale 19 (L j)
    | 1=>scale 27 (L j)-scale 17 (R j)
    | 2=>phase s 0 j+gap
    | _=>phase s 1 j+gap
  else
    let j:=(i-55)/6;let k:=(j+1)%5
    let t:=(i-55)%6/3;let U:=phase s t k
    let c:=pay s j (1-t)
    let C:=G j+G k+scale 2 (U+gap)
    let V:= match (i-55)%3 with
      | 0=>R j+G j
      | 1=>c+F k+G k
      | _=>jump j+U
    scale 1000 (C-V)+lap

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1600000 in
theorem rowAt_correct (s:Pattern)(i:Nat)(small:i<85):(rows s)[i]?=some (rowAt s i):=by
  interval_cases i <;> rfl

def chooseRow (s:Pattern)(more:List Form)(i:Nat):Form:=
  if i<85 then rowAt s i else more[i-85]?.getD 0
def weights (s:Pattern)(more:List Form):List (Nat×Nat)→Form
| []=>0
| (i,n)::r=>scale n (chooseRow s more i)+weights s more r

theorem weight_pos {s:Pattern}{more:List Form}{x:Point}(base:∀v∈rows s,0≤val v x)(extra:∀v∈more,0≤val v x)
    (ks:List (Nat×Nat)):0≤val (weights s more ks) x:=by
  induction ks with
  | nil=>simp only [weights,val_zero,le_refl]
  | cons a r ih=>
    rcases a with ⟨i,n⟩
    have non:0≤val (chooseRow s more i) x:=by
      unfold chooseRow;split_ifs with h
      · exact base _ (List.mem_of_getElem? (rowAt_correct s i h))
      · cases e:more[i-85]? with
        | none=>simp only [Option.getD_none,val_zero,le_refl]
        | some v=>exact extra v (List.mem_of_getElem? e)
    rw [weights,val_add,val_scale];exact add_nonneg (mul_nonneg (by positivity) non) ih

def fastLeaf (s:Pattern)(more:List Form)(c:Cert):Bool:=
  decide (0<c.den ∧ weights s more c.weights= -scale c.den lap)
def fast (s:Pattern)(more:List Form)(j:Nat):Tree→Bool
| .leaf c=>fastLeaf s more c
| .split l r=>decide (j<5) && fast s (more++[(choice s j).1]) (j+1) l &&
  fast s (more++[(choice s j).2]) (j+1) r

theorem fast_sound {s:Pattern}{x:Point}(pp:0<val lap x)(base:∀v∈rows s,0≤val v x)
    (pick:∀i,i<5→0≤val (choice s i).1 x ∨ 0≤val (choice s i).2 x)
    (tr:Tree)(j:Nat)(more:List Form)(ok:fast s more j tr=true)(good:∀v∈more,0≤val v x):False:=by
  induction tr generalizing more j with
  | leaf c=>
    change decide _=true at ok
    obtain ⟨dp,eq⟩:=of_decide_eq_true ok
    have nn:=weight_pos base good c.weights
    rw [eq,val_neg,val_scale] at nn
    have p:0<(c.den:ℝ):=by exact_mod_cast dp
    have h:=mul_pos p pp;push_cast at nn;linarith
  | split l r ih1 ih2=>
    change (_ && _ && _)=true at ok
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨d,e⟩:=Bool.and_eq_true_iff.mp a
    rcases pick j (of_decide_eq_true d) with w|w
    · apply ih1 _ _ e;intro v hv
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with h|eq;exact good v h;exact eq ▸ w
    · apply ih2 _ _ b;intro v hv
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with h|eq;exact good v h;exact eq ▸ w

theorem fast_forces {s:Pattern}{x:Point}{tr:Tree}(ok:fast s [] 0 tr=true)
    (pp:0<val lap x)(base:∀v∈coreRows s,0≤val v x)
    (heights:∀j,j<5→0≤val (choice s j).1 x ∨ 0≤val (choice s j).2 x):∃v∈priceRows s,val v x<0:=by
  by_contra! none;apply fast_sound pp _ heights _ _ _ ok (by simp)
  intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
end CollatzLib.CycleShape.FiveRuns
