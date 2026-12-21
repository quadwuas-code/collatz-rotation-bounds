import CollatzLib.SixApplyTree
namespace CollatzLib.CycleShape.FiveRuns.SixPrice.Radix
def sf (n:Nat):Site:=⟨n%6,Nat.mod_lt _ (by decide)⟩
def tf (n:Nat):Side:=⟨n%2,Nat.mod_lt _ (by decide)⟩
/-- Compact, total input decoder. Every index is mapped to an actual
mathematical row; even incorrectly encoded input cannot create extra
hypotheses. The separate row-availability check is unchanged. -/
def codeRow (q:Nat):Row:=
  if q < 33 then .coord ⟨q%33,Nat.mod_lt _ (by decide)⟩ else
  if q < 40 then match q-33 with
    | 0=>.big | 1=>.minX | 2=>.minY
    | z+3=>.close (tf (z/2)) (z%2==1)
  else if q < 64 then
    let z:=q-40;let i:=sf (z/4)
    match z%4 with | 0=>.slope i false | 1=>.slope i true | n+2=>.pos i (tf n)
  else if q < 124 then
    let z:=q-64;let i:=sf (z/10);let v:=tf ((z%10)/5);let c:=z%5
    let u:=tf (if c < 2 then 0 else 1);let n:=if c < 2 then c else c-2
    .one i v u ⟨n%(2+u.val),Nat.mod_lt _ (by omega)⟩
  else if q < 136 then .assumed (.side (sf ((q-124)/2)) (q%2==1))
  else if q < 148 then .assumed (.length (sf ((q-136)/2)) (q%2==1))
  else
    let z:=q-148
    .two (sf (z/64)) (tf (z/32)) (tf (z/16)) (tf (z/8)) (tf (z/4))
      ⟨z%4,Nat.mod_lt _ (by decide)⟩

def digits:Nat→Nat→Weighted
| 0,_=>[]
| n+1,p=>((p%2^70)/1024,codeRow (p%1024))::digits n (p/2^70)
def packed (den n dat:Nat):Tree:=.leaf den (digits n dat)
end CollatzLib.CycleShape.FiveRuns.SixPrice.Radix
