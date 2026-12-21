import CollatzLib.SixApplyRadix
namespace CollatzLib.CycleShape.FiveRuns.SixPrice.Radix
instance : Add Lin:=⟨.add⟩
instance : Sub Lin:=⟨.sub⟩
instance : Zero Lin:=⟨.zero⟩
def aN (i:Nat):Lin:=.atom ⟨i%33,Nat.mod_lt _ (by decide)⟩
def l (i:Nat):Lin:=aN i
def e (i:Nat):Lin:=aN (6+i)
def r (i:Nat):Lin:=aN (12+i)
def jmp (i:Nat):Lin:=aN (18+i)
def g (i:Nat):Lin:=aN (27+i)
def I (t:Nat):Lin:=aN (if t=0 then 24 else 25)
def gap:Lin:=aN 26
def F (i:Nat):Lin:=l i+e i
def per:Lin:=l 0+l 1+l 2+l 3+l 4+l 5
def bear (s:List Nat)(t i:Nat):Lin:=if s[i]?.getD 0=t then jmp i else 0
def ph (s:List Nat)(t:Nat):Nat→Lin
| 0=>I t
| i+1=>ph s t i+r i-F i-bear s t i
def ch (i:Nat)(u:Lin)(spl:Nat):Lin:=if spl=0 then jmp i+u+gap else .smul 2 (u+gap)
def mag (i:Nat)(u:Lin)(spl:Nat):Lin:=jmp i+u-(if spl=0 then gap else 0)
def cost1 (s:List Nat)(i t h:Nat):Lin:=
  let n:=(i+1)%6;g i+g n+ch i (ph s t n) h
def val1 (s:List Nat)(i t h:Nat):Lin:=
  let n:=(i+1)%6
  match h with
  | 0=>r i+g i
  | 1=>bear s (1-t) i+F n+g n
  | _=>jmp i+ph s t n
def cost2 (s:List Nat)(i t w h z:Nat):Lin:=
  let n:=(i+1)%6;let o:=(n+1)%6
  g i+g o+ch i (ph s t n) h+ch n (ph s w o) z
def val2 (s:List Nat)(i t w h z n:Nat):Lin:=
  let k:=(i+1)%6;let o:=(k+1)%6
  let p:=bear s (1-t) i+F k;let q:=bear s (1-w) k+F o
  match n with
  | 0=>r i+r k+g i
  | 1=>r k+mag i (ph s t k) h
  | 2=>p+mag k (ph s w o) z
  | _=>p+q+g o

def point (d:Data)(i:Nat):ℝ:=
  if i < 6 then d.L i else if i < 12 then d.E (i-6) else if i < 18 then d.R (i-12)
  else if i < 24 then d.J (i-18) else if i=24 then d.x else if i=25 then d.y else if i=26 then d.eta else d.G (i-27)
abbrev ev (d:Data)(x:Lin):ℝ:=x.value (point d)
@[simp] theorem ev_add (d:Data)(a b:Lin):ev d (a+b)=ev d a+ev d b:=rfl
@[simp] theorem ev_sub (d:Data)(a b:Lin):ev d (a-b)=ev d a-ev d b:=rfl
@[simp] theorem ev_zero (d:Data):ev d 0=0:=rfl
@[simp] theorem ev_scale (d:Data)(k:Nat)(a:Lin):ev d (.smul k a)=(k:ℝ)*ev d a:=rfl
theorem ev_a (d:Data)(n:Nat)(h:n < 33):ev d (aN n)=point d n:=by simp [ev,aN,Lin.value,Nat.mod_eq_of_lt h]
@[simp] theorem ev_l (d:Data){n:Nat}(h:n < 6):ev d (l n)=d.L n:=by rw [l,ev_a _ _ (by omega)];simp [point,h]
@[simp] theorem ev_e (d:Data){n:Nat}(h:n < 6):ev d (e n)=d.E n:=by interval_cases n <;> rfl
@[simp] theorem ev_r (d:Data){n:Nat}(h:n < 6):ev d (r n)=d.R n:=by interval_cases n <;> rfl
@[simp] theorem ev_j (d:Data){n:Nat}(h:n < 6):ev d (jmp n)=d.J n:=by interval_cases n <;> rfl
@[simp] theorem ev_g (d:Data){n:Nat}(h:n < 6):ev d (g n)=d.G n:=by interval_cases n <;> rfl
@[simp] theorem ev_gap (d:Data):ev d gap=d.eta:=rfl
@[simp] theorem ev_I (d:Data)(t:Nat):ev d (I t)=(if t=0 then d.x else d.y):=by by_cases a:t=0 <;> simp [I,a] <;> rfl
@[simp] theorem ev_F (d:Data){i:Nat}(h:i < 6):ev d (F i)=d.F i:=by simp [F,Data.F,h]
@[simp] theorem ev_bear (d:Data)(s:List Nat)(t:Nat){i:Nat}(h:i < 6):ev d (bear s t i)=d.pay s t i:=by
  by_cases eq:s[i]?.getD 0=t <;> simp [bear,Data.pay,eq,h]
@[simp] theorem ev_per (d:Data):ev d per=d.period:=rfl
@[simp] theorem ev_ph (d:Data)(s:List Nat)(t:Nat){n:Nat}(nl:n≤6):ev d (ph s t n)=d.phase s t n:=by
  induction n with
  | zero=>simp [ph,Data.phase]
  | succ i ih=>have h:i < 6:=by omega
               simp [ph,Data.phase,ih h.le,h]
@[simp] theorem ev_ch (d:Data){i:Nat}(il:i < 6)(u:Lin)(k:Nat):ev d (ch i u k)=d.charge i (ev d u) k:=by
  by_cases z:k=0 <;> simp [ch,Data.charge,z,il]
@[simp] theorem ev_mag (d:Data){i:Nat}(il:i < 6)(u:Lin)(k:Nat):ev d (mag i u k)=d.resmag i (ev d u) k:=by
  by_cases z:k=0 <;> simp [mag,Data.resmag,z,il]
@[simp] theorem ev_cost1 (d:Data)(s:List Nat){i:Nat}(il:i < 6)(t k:Nat):
    ev d (cost1 s i t k)=d.firstCost s i t k:=by
  have n:(i+1)%6 < 6:=Nat.mod_lt _ (by decide)
  simp [cost1,Data.firstCost,il,n,n.le]
@[simp] theorem ev_val1 (d:Data)(s:List Nat){i:Nat}(il:i < 6)(t k:Nat):
    ev d (val1 s i t k)=d.firstMag s i t k:=by
  have n:(i+1)%6 < 6:=Nat.mod_lt _ (by decide)
  rcases k with (_|_|k) <;> simp [val1,Data.firstMag,il,n,n.le]
@[simp] theorem ev_cost2 (d:Data)(s:List Nat){i:Nat}(il:i < 6)(t w k z:Nat):
    ev d (cost2 s i t w k z)=d.secondCost s i t w k z:=by
  have n:(i+1)%6 < 6:=Nat.mod_lt _ (by decide)
  have o:((i+1)%6+1)%6 < 6:=Nat.mod_lt _ (by decide)
  have o2:(i+1+1)%6 < 6:=Nat.mod_lt _ (by decide)
  simp [cost2,Data.secondCost,il,n,n.le,o,o.le,o2,o2.le]
@[simp] theorem ev_val2 (d:Data)(s:List Nat){i:Nat}(il:i < 6)(t w k z v:Nat):
    ev d (val2 s i t w k z v)=d.secondMag s i t w k z v:=by
  have n:(i+1)%6 < 6:=Nat.mod_lt _ (by decide)
  have o:((i+1)%6+1)%6 < 6:=Nat.mod_lt _ (by decide)
  have o2:(i+1+1)%6 < 6:=Nat.mod_lt _ (by decide)
  rcases v with (_|_|_|v) <;> simp [val2,Data.secondMag,il,n,n.le,o,o.le,o2,o2.le]
end CollatzLib.CycleShape.FiveRuns.SixPrice.Radix
