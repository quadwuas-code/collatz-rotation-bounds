import CollatzLib.SixApplyForms
namespace CollatzLib.CycleShape.FiveRuns.SixPrice.Radix
abbrev Site:=Fin 6
abbrev Side:=Fin 2
def nx (i:Site):Site:=⟨(i.val+1)%6,Nat.mod_lt _ (by decide)⟩
def sideform (s:List Nat)(i:Site)(b:Bool):Lin:=ph s (if b then 1 else 0) i.val+gap-g i.val-F i.val
def lenform (i:Site)(b:Bool):Lin:=if b then l i.val-gap else gap-l i.val
inductive Fact where
| side (i:Site)(b:Bool)
| length (i:Site)(b:Bool)
deriving DecidableEq
def Fact.expr (s:List Nat):Fact→Lin
| .side i b=>sideform s i b
| .length i b=>lenform i b
def Valid (d:Data)(s:List Nat)(path:List Fact):Prop:=∀q∈path,0 ≤ ev d (q.expr s)
inductive Row where
| coord (i:Fin 33)
| big | minX | minY
| close (t:Side)(upper:Bool)
| slope (i:Site)(upper:Bool)
| pos (i:Site)(t:Side)
| one (i:Site)(v u:Side)(q:Fin (2+u.val))
| assumed (f:Fact)
| two (i:Site)(v w u z:Side)(q:Fin 4)

def Row.expr (s:List Nat)(tau:Site):Row→Lin
| .coord i=>.atom i
| .big=>per - .smul 1048576 gap
| .minX=>e 0+gap-ph s 0 0
| .minY=>e tau+gap-ph s 1 tau
| .close t b=>if b then ph s t 6-ph s t 0+gap else ph s t 0-ph s t 6
| .slope i b=>if b then .smul 27 (l i)- .smul 17 (r i) else .smul 12 (r i)- .smul 19 (l i)
| .pos i t=>ph s t i+gap
| .one i v u q=>.smul 1000 (cost1 s i v u-val1 s i v q)+per
| .assumed f=>f.expr s
| .two i v w u z q=>.smul 1000 (cost2 s i v w u z-val2 s i v w u z q)+per

def Row.usable (path:List Fact):Row→Bool
| .assumed f=>decide (f∈path)
| .two i ..=>decide (Fact.length (nx i) true∈path)
| _=>true

private theorem coordnn (d:Data){s:List Nat}{ta:Nat}(b:d.Core s ta)(i:Fin 33):0 ≤ point d i.val:=by
  unfold point;split_ifs with h0 h1 h2 h3 h4 h5 h6
  · exact b.nnL _ h0
  · exact b.nnE _ (by omega)
  · exact b.nnR _ (by omega)
  · exact b.nnJ _ (by omega)
  · exact b.nx
  · exact b.ny
  · exact b.ne
  · exact b.nnG _ (by have k:=i.isLt;omega)

theorem Row.true_of_good {d:Data}{s:List Nat}{ta:Site}(b:d.Core s ta)(ns:d.NoSave s)
    {path:List Fact}(good:Valid d s path)(q:Row)(ok:q.usable path=true):
    0 ≤ ev d (q.expr s ta):=by
  cases q with
  | coord i=>exact coordnn d b i
  | big=>simpa [Row.expr] using b.big
  | minX=>simpa [Row.expr,show 0 < 6 by decide,show 0≤6 by decide] using b.minX
  | minY=>simpa [Row.expr,ta.isLt,ta.isLt.le] using b.minY
  | close t hi=>
    have tl:t.val≤1:=by have z:=t.isLt;omega
    cases hi
    · simpa [Row.expr] using b.closeA _ tl
    · simpa [Row.expr] using b.closeB _ tl
  | slope i hi=>
    cases hi
    · simpa [Row.expr,i.isLt] using b.slopeA _ i.isLt
    · simpa [Row.expr,i.isLt] using b.slopeB _ i.isLt
  | pos i t=>
    simpa [Row.expr,i.isLt.le] using b.positivePhase _ i.isLt _ (show t.val≤1 by have h:=t.isLt;omega)
  | one i v u q=>
    have hh:=ns.one i i.isLt v (by have z:=v.isLt;omega) u (by have z:=u.isLt;omega) q q.isLt
    simpa [Row.expr,i.isLt] using hh
  | assumed f=>exact good f (of_decide_eq_true ok)
  | two i v w u z q=>
    have mem:Fact.length (nx i) true∈path:=of_decide_eq_true ok
    have pos:=good _ mem
    have en:d.eta ≤ d.L ((i.val+1)%6):=by
      have il:(i.val+1)%6 < 6:=Nat.mod_lt _ (by decide)
      simpa [Fact.expr,lenform,nx,il] using pos
    have hh:=ns.two i i.isLt en v (by have a:=v.isLt;omega) w (by have a:=w.isLt;omega)
      u (by have a:=u.isLt;omega) z (by have a:=z.isLt;omega) q q.isLt
    simpa [Row.expr,i.isLt] using hh

inductive Fork where
| dir (i:Site)
| time (i:Site)
def Fork.fact :Fork→Bool→Fact
| .dir i,b=>.side i b
| .time i,b=>.length i b

theorem split_good {d:Data}{s:List Nat}{ta:Nat}(b:d.Core s ta){path:List Fact}
    (curr:Valid d s path)(k:Fork):Valid d s (k.fact false::path) ∨ Valid d s (k.fact true::path):=by
  have ex:0 ≤ ev d ((k.fact false).expr s) ∨ 0 ≤ ev d ((k.fact true).expr s):=by
    cases k with
    | dir i=>simpa [Fork.fact,Fact.expr,sideform,i.isLt,i.isLt.le] using b.direction i i.isLt
    | time i=>
      simpa [Fork.fact,Fact.expr,lenform,i.isLt] using le_total (d.L i) d.eta
  have more (v:Bool)(hv:0 ≤ ev d ((k.fact v).expr s)):Valid d s (k.fact v::path):=by
    intro q h;rcases List.mem_cons.mp h with e|e;exact e ▸ hv;exact curr q e
  rcases ex with hl|hr
  · exact Or.inl (more false hl)
  · exact Or.inr (more true hr)
end CollatzLib.CycleShape.FiveRuns.SixPrice.Radix
