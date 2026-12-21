import CollatzLib.AnyRunLocal
namespace CollatzLib.CycleShape.FiveRuns.SixPrice

structure Data where
  L : Nat → ℝ
  E : Nat → ℝ
  R : Nat → ℝ
  J : Nat → ℝ
  G : Nat → ℝ
  x : ℝ
  y : ℝ
  eta : ℝ
namespace Data
variable (d:Data)
def F (i:Nat):ℝ:=d.L i+d.E i
def period:ℝ:=d.L 0+d.L 1+d.L 2+d.L 3+d.L 4+d.L 5
def pay (s:List Nat)(t i:Nat):ℝ:=if s[i]?.getD 0=t then d.J i else 0
def phase (s:List Nat)(t:Nat):Nat→ℝ
| 0=>if t=0 then d.x else d.y
| i+1=>phase s t i+d.R i-d.F i-d.pay s t i
def charge (i:Nat)(u:ℝ)(split:Nat):ℝ:=if split=0 then d.J i+u+d.eta else 2*(u+d.eta)
def resmag (i:Nat)(u:ℝ)(split:Nat):ℝ:=d.J i+u-if split=0 then d.eta else 0
def firstCost (s:List Nat)(i side split:Nat):ℝ:=
  let j:=(i+1)%6;d.G i+d.G j+d.charge i (d.phase s side j) split
def firstMag (s:List Nat)(i side term:Nat):ℝ:=
  let j:=(i+1)%6
  match term with
  | 0=>d.R i+d.G i
  | 1=>d.pay s (1-side) i+d.F j+d.G j
  | _=>d.J i+d.phase s side j
def secondCost (s:List Nat)(i v w u z:Nat):ℝ:=
  let j:=(i+1)%6;let k:=(j+1)%6
  d.G i+d.G k+d.charge i (d.phase s v j) u+d.charge j (d.phase s w k) z
def secondMag (s:List Nat)(i v w u z term:Nat):ℝ:=
  let j:=(i+1)%6;let k:=(j+1)%6
  let f:=d.pay s (1-v) i+d.F j;let g:=d.pay s (1-w) j+d.F k
  match term with
  | 0=>d.R i+d.R j+d.G i
  | 1=>d.R j+d.resmag i (d.phase s v j) u
  | 2=>f+d.resmag j (d.phase s w k) z
  | _=>f+g+d.G k

structure Core (s:List Nat)(tau:Nat):Prop where
  positive : 0<d.period
  nnL : ∀i,i<6 → 0≤d.L i
  nnE : ∀i,i<6 → 0≤d.E i
  nnR : ∀i,i<6 → 0≤d.R i
  nnJ : ∀i,i<6 → 0≤d.J i
  nnG : ∀i,i<6 → 0≤d.G i
  nx : 0≤d.x
  ny : 0≤d.y
  ne : 0≤d.eta
  big : 0≤d.period-1048576*d.eta
  minX : 0≤d.E 0+d.eta-d.phase s 0 0
  minY : 0≤d.E tau+d.eta-d.phase s 1 tau
  closeA : ∀t,t≤1 → 0≤d.phase s t 0-d.phase s t 6
  closeB : ∀t,t≤1 → 0≤d.phase s t 6-d.phase s t 0+d.eta
  slopeA : ∀i,i<6 → 0≤12*d.R i-19*d.L i
  slopeB : ∀i,i<6 → 0≤27*d.L i-17*d.R i
  positivePhase : ∀i,i<6 → ∀t,t≤1 → 0≤d.phase s t i+d.eta
  direction : ∀i,i<6 →
    0≤d.phase s 0 i+d.eta-d.G i-d.F i ∨ 0≤d.phase s 1 i+d.eta-d.G i-d.F i

/-- Negation of every allowable one- and two-panel price saving.
Admissibility of a joined equation is required only for the right
extension at the interior panel with length at least eta. -/
structure NoSave (s:List Nat):Prop where
  one : ∀i,i<6 → ∀v,v≤1 → ∀u,u≤1 → ∀h,h<2+u →
    0≤1000*(d.firstCost s i v u-d.firstMag s i v h)+d.period
  two : ∀i,i<6 → d.eta≤d.L ((i+1)%6) →
    ∀v,v≤1 → ∀w,w≤1 → ∀u,u≤1 → ∀z,z≤1 → ∀h,h<4 →
      0≤1000*(d.secondCost s i v w u z-d.secondMag s i v w u z h)+d.period
end Data
end CollatzLib.CycleShape.FiveRuns.SixPrice
