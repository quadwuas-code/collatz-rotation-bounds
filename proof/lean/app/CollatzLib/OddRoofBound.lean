import CollatzLib.OddRoofTracks
namespace CollatzLib.CycleShape.OddRoof

def prev (a:Nat)(e:Nat→Nat)(p:Point):Point:=
  if p.2=0 then let j:=(p.1+(a-1))%a;(j,e j-1) else (p.1,p.2-1)

theorem prev_step {a:Nat}{e:Nat→Nat}{p:Point}(ap:0<a)(g:Good a e p):prev a e (step a e p)=p:=by
  rcases p with ⟨i,t⟩;obtain ⟨il,tl⟩:=g
  dsimp only [prev,step] at *
  by_cases h:t+1<e i
  · rw [if_pos h];simp
  · rw [if_neg h];dsimp only
    have back:((i+1)%a+(a-1))%a=i:=by rw [Nat.mod_add_mod,show i+1+(a-1)=i+a by omega,Nat.add_mod_right,Nat.mod_eq_of_lt il]
    have eq:e i-1=t:=by change t<e i at tl;omega
    change (if (0:Nat)=0 then (((i+1)%a+(a-1))%a,e (((i+1)%a+(a-1))%a)-1) else ((i+1)%a,0-1))=(i,t)
    rw [if_pos rfl,back,eq]

def rewind (a:Nat)(e:Nat→Nat):Nat→Point→Point
  | 0,p=>p
  | n+1,p=>prev a e (rewind a e n p)

theorem rewind_walk {a:Nat}{e:Nat→Nat}(ap:0<a)(ep:∀i,0<e i)(j:Nat){p:Point}(good:Good a e p):
    rewind a e j (walk a e j p)=p:=by
  induction j generalizing p with
  | zero=>rfl
  | succ j ih=>rw [walk,rewind,ih (step_good ap ep good),prev_step ap good]

def crossingCodes (a k:Nat)(e:Nat→Nat)(n:Nat):Finset (List Nat):=
  (Finset.range n).biUnion (fun j=>(anchors a k e).image (fun h=>roofWord a e n (rewind a e j h)))

theorem crossing_bound (a k n:Nat)(e:Nat→Nat):
    (crossingCodes a k e n).card≤n*(anchors a k e).card:=by
  calc
    _≤∑j∈Finset.range n, ((anchors a k e).image (fun h=>roofWord a e n (rewind a e j h))).card:=Finset.card_biUnion_le
    _≤∑_∈Finset.range n,(anchors a k e).card:=Finset.sum_le_sum (fun _ _=>Finset.card_image_le)
    _=_:=by simp

def liftSites (R:Finset Nat)(e:Nat→Nat):Finset Point:=R.biUnion (fun i=>(Finset.range (e i)).image (fun t=>(i,t)))
def binaryFactors (a:Nat)(e:Nat→Nat)(n:Nat):Finset (List Nat):=(siteSet a e).image (roofWord a e n)

theorem lift_site_bound (R:Finset Nat)(e:Nat→Nat):(liftSites R e).card≤∑i∈R,e i:=by
  calc
    _≤∑i∈R,((Finset.range (e i)).image (fun t=>(i,t))).card:=Finset.card_biUnion_le
    _≤_:=Finset.sum_le_sum (fun i _=>Finset.card_image_le.trans (Finset.card_range _).le)

/-- Every binary factor is determined by one exceptional all-zero word,
one starting site in a transversal, or an offset from one of two marked
sites per mismatched valuation. Roof heights do not multiply n. -/
theorem section_factor_bound {a k n:Nat}(ap:0<a)(e:Nat→Nat)(ep:∀i,0<e i)(R:Finset Nat)
    (reach:∀i,i<a→∃r,(i+r*k)%a∈R):
    (binaryFactors a e n).card≤2*(bad a k e).card*n+(∑i∈R,e i)+1:=by
  classical
  let Z:=List.replicate n (0:Nat)
  let C:=crossingCodes a k e n
  let D:=(liftSites R e).image (roofWord a e n)
  have small:(binaryFactors a e n)⊆insert Z (C∪D):=by
    intro w ww
    obtain ⟨p,pg,wp⟩:=Finset.mem_image.mp ww
    have gp:=mem_site.mp pg
    by_cases wz:w=Z
    · exact Finset.mem_insert.mpr (Or.inl wz)
    by_cases wc:w∈C
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl wc)))
    have avoid (q:Point)(gq:Good a e q)(word:roofWord a e n q=w):avoids a k e n q:=by
      intro j jl hit
      apply wc;apply Finset.mem_biUnion.mpr
      refine ⟨j,Finset.mem_range.mpr jl,Finset.mem_image.mpr ⟨walk a e j q,hit,?_⟩⟩
      rw [rewind_walk ap ep j gq,word]
    let q:=fun r:Nat=>(((p.1+r*k)%a,p.2):Point)
    have orbit (r:Nat):Good a e (q r) ∧ roofWord a e n (q r)=w:=by
      induction r with
      | zero=>
        have eql:q 0=p:=by rcases p with ⟨i,t⟩;simp only [q,Nat.zero_mul,Nat.add_zero,Nat.mod_eq_of_lt gp.1]
        rw [eql];exact ⟨gp,wp⟩
      | succ r ih=>
        have eq:q (r+1)=liftK a k (q r):=by dsimp [q,liftK];rw [Nat.mod_add_mod];congr 2;ring
        rw [eq]
        rcases zero_or_transport ap ep ih.1 (avoid _ ih.1 ih.2) with z|⟨ng,eqw⟩
        · exact False.elim (wz (ih.2.symm.trans z))
        · exact ⟨ng,eqw.symm.trans ih.2⟩
    obtain ⟨r,rr⟩:=reach p.1 gp.1
    have h:=orbit r
    apply Finset.mem_insert.mpr;right;apply Finset.mem_union.mpr;right
    apply Finset.mem_image.mpr;refine ⟨q r,?_,h.2⟩
    apply Finset.mem_biUnion.mpr;exact ⟨(p.1+r*k)%a,rr,Finset.mem_image.mpr ⟨p.2,Finset.mem_range.mpr h.1.2,rfl⟩⟩
  have union:=Finset.card_union_le C D
  have ins:=Finset.card_insert_le Z (C∪D)
  have dc:D.card≤∑i∈R,e i:=Finset.card_image_le.trans (lift_site_bound R e)
  have cc:C.card≤2*(bad a k e).card*n:=by
    rw [Nat.mul_comm _ n];exact (crossing_bound a k n e).trans (Nat.mul_le_mul_left _ (card_anchors a k e))
  have hit:=Finset.card_le_card small;omega
end CollatzLib.CycleShape.OddRoof
