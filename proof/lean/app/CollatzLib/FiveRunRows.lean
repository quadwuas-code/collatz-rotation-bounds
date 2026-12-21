import CollatzLib.ThreeLapLocal
namespace CollatzLib.CycleShape.FiveRuns
/- Order-independent local four-term cost certificate, five runs. -/
abbrev Form:=Fin 28→ℤ
abbrev Point:=Fin 28→ℝ
def u (j:Nat):Form:=fun i=>if i.val=j then 1 else 0
def scale (n:ℤ)(f:Form):Form:=fun i=>n*f i
noncomputable def val (f:Form)(x:Point):ℝ:=∑i,(f i:ℝ)*x i
theorem val_zero (x:Point):val 0 x=0:=by simp [val]
theorem val_add (f g:Form)(x:Point):val (f+g) x=val f x+val g x:=by
  simp only [val,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]
theorem val_neg (f:Form)(x:Point):val (-f) x= -val f x:=by
  simp only [val,Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]
theorem val_scale (n:ℤ)(f:Form)(x:Point):val (scale n f) x=(n:ℝ)*val f x:=by
  simp only [val,scale,Int.cast_mul,mul_assoc,Finset.mul_sum]

def combo (rows:List Form):List (Nat×Nat)→Form
| []=>0
| (i,n)::r=>scale n (rows[i]?.getD 0)+combo rows r
theorem combo_nonneg {rows:List Form}{x:Point}(good:∀v∈rows,0≤val v x)(ks:List (Nat×Nat)):
    0≤val (combo rows ks) x:=by
  induction ks with
  | nil=>simp only [combo,val_zero,le_refl]
  | cons a ks ih=>
    rcases a with ⟨i,n⟩
    have pos:0≤val (rows[i]?.getD 0) x:=by
      cases e:rows[i]? with
      | none=>simp only [Option.getD_none,val_zero,le_refl]
      | some v=>exact good v (List.mem_of_getElem? e)
    rw [combo,val_add,val_scale]
    exact add_nonneg (mul_nonneg (by positivity) pos) ih

/-- Shallow positive-combination certificate. Each leaf may use either
side of the indicated disjunction. Out-of-range row indices give zero. -/
structure Cert where
  den:Nat
  weights:List (Nat×Nat)
  deriving DecidableEq
def certOK (P:Form)(rows:List Form)(c:Cert):Bool:= decide (0<c.den ∧ combo rows c.weights= -scale c.den P)
theorem cert_sound {P:Form}{rows:List Form}{c:Cert}{x:Point}(valid:certOK P rows c=true)
    (pp:0<val P x)(good:∀v∈rows,0≤val v x):False:=by
  change decide _=true at valid
  obtain ⟨dp,eq⟩:=of_decide_eq_true valid
  have nn:=combo_nonneg good c.weights
  rw [eq,val_neg,val_scale] at nn
  have pos:0<(c.den:ℝ):=by exact_mod_cast dp
  have h:=mul_pos pos pp
  push_cast at nn;linarith

structure Pattern where
  signs:List Nat
  tau:Nat
  deriving DecidableEq
def L (j:Nat):Form:=u (j%5)
def E (j:Nat):Form:=u (5+j%5)
def R (j:Nat):Form:=u (10+j%5)
def jump (j:Nat):Form:=u (15+j%5)
def init (side:Nat):Form:=u (20+side)
def gap:Form:=u 22
def G (j:Nat):Form:=u (23+j%5)
def F (j:Nat):Form:=L j+E j
def side (s:Pattern)(j:Nat):Nat:=s.signs[j%5]?.getD 0
def pay (s:Pattern)(j t:Nat):Form:=if side s j=t then jump j else 0
def phase (s:Pattern)(t j:Nat):Form:=
  init t + ((List.range j).map (fun i=>R i-F i-pay s i t)).sum
def lap:Form:=((List.range 5).map L).sum

def coreRows (s:Pattern):List Form:=
  ((List.range 28).map u) ++
  [lap-scale 1048576 gap,E 0+gap-phase s 0 0,E s.tau+gap-phase s 1 s.tau,
   phase s 0 0-phase s 0 5,phase s 0 5-phase s 0 0+gap,
   phase s 1 0-phase s 1 5,phase s 1 5-phase s 1 0+gap] ++
  ((List.range 5).flatMap (fun j=>[scale 12 (R j)-scale 19 (L j),scale 27 (L j)-scale 17 (R j),
    phase s 0 j+gap,phase s 1 j+gap]))
def choice (s:Pattern)(j:Nat):Form×Form:=
  (phase s 0 j+gap-G j-F j,phase s 1 j+gap-G j-F j)
def priceRows (s:Pattern):List Form:=(List.range 5).flatMap fun j=>
  let k:=(j+1)%5
  [(phase s 0 k,pay s j 1),(phase s 1 k,pay s j 0)].flatMap fun (U,ex)=>
  let cost:=G j+G k+scale 2 (U+gap)
  [R j+G j,ex+F k+G k,jump j+U].map (fun v=>scale 1000 (cost-v)+lap)
def rows (s:Pattern):List Form:=coreRows s++priceRows s
inductive Tree where
| leaf (c:Cert)
| split (l r:Tree)
def verifyTree (s:Pattern)(rs:List Form)(j:Nat):Tree→Bool
| .leaf c=>certOK lap rs c
| .split l r=>decide (j<5) &&
  verifyTree s (rs++[(choice s j).1]) (j+1) l &&
  verifyTree s (rs++[(choice s j).2]) (j+1) r

theorem tree_sound {s:Pattern}{x:Point}(pp:0<val lap x)
    (pick:∀i,i<5→0≤val (choice s i).1 x ∨ 0≤val (choice s i).2 x)
    (tree:Tree)(j:Nat)(rs:List Form)(valid:verifyTree s rs j tree=true)(good:∀v∈rs,0≤val v x):False:=by
  induction tree generalizing rs j with
  | leaf c=>exact cert_sound valid pp good
  | split l r ih1 ih2=>
    change (_ && _ && _)=true at valid
    obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp valid
    obtain ⟨d,e⟩:=Bool.and_eq_true_iff.mp a
    rcases pick j (of_decide_eq_true d) with w|w
    · apply ih1 _ _ e;intro v hv
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with h|eq;exact good v h;exact eq ▸ w
    · apply ih2 _ _ b;intro v hv
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with h|eq;exact good v h;exact eq ▸ w

theorem forces {s:Pattern}{x:Point}{tr:Tree}(ok:verifyTree s (rows s) 0 tr=true)
    (pp:0<val lap x)(base:∀v∈coreRows s,0≤val v x)
    (heights:∀j,j<5→0≤val (choice s j).1 x ∨ 0≤val (choice s j).2 x):
    ∃v∈priceRows s,val v x<0:=by
  by_contra! none;apply tree_sound pp heights _ _ _ ok
  intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
end CollatzLib.CycleShape.FiveRuns
