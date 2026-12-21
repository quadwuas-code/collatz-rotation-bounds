import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Grind
namespace CollatzLib.CycleShape.Packed
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def bit (j x : Nat) : Nat := (x.testBit j).toNat
def unpack (j : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => bit j x+2*unpack j xs

def sumBit (a b c : Nat) : Nat := a ^^^ b ^^^ c
def carryBit (a b c : Nat) : Nat := (a &&& b) ||| (c &&& (a ^^^ b))

private theorem bit_add (j a b c : Nat) :
    bit j (sumBit a b c)+2*bit j (carryBit a b c)=bit j a+bit j b+bit j c := by
  unfold bit sumBit carryBit
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases a.testBit j <;> cases b.testBit j <;> cases c.testBit j <;> decide

def bump (c : Nat) : List Nat → List Nat
  | [] => [c]
  | a::as => sumBit a 0 c :: bump (carryBit a 0 c) as

def padd (c : Nat) : List Nat → List Nat → List Nat
  | [], bs => bump c bs
  | a::as, [] => bump c (a::as)
  | a::as,b::bs => sumBit a b c :: padd (carryBit a b c) as bs

theorem bump_spec (j c : Nat) (xs : List Nat) :
    unpack j (bump c xs)=bit j c+unpack j xs := by
  induction xs generalizing c with
  | nil => simp [unpack,bump]
  | cons x xs ih =>
    change bit j (sumBit x 0 c)+2*unpack j (bump (carryBit x 0 c) xs)=bit j c+(bit j x+2*unpack j xs)
    rw [ih]
    have h:=bit_add j x 0 c
    simp [bit] at h
    unfold bit at *
    omega

theorem add_spec (j c : Nat) (xs ys : List Nat) :
    unpack j (padd c xs ys)=bit j c+unpack j xs+unpack j ys := by
  induction xs generalizing c ys with
  | nil => simp [unpack,padd,bump_spec]
  | cons x xs ih =>
    cases ys with
    | nil => simp [unpack,padd,bump_spec]
    | cons y ys =>
      change bit j (sumBit x y c)+2*unpack j (padd (carryBit x y c) xs ys)=_
      rw [ih]
      simp only [unpack]
      have h:=bit_add j x y c
      omega

def trim : List Nat → List Nat
  | [] => []
  | a::xs =>
    match trim xs with
    | [] => if a=0 then [] else [a]
    | b::ys => a::b::ys

theorem trim_spec (j : Nat) (xs : List Nat) : unpack j (trim xs)=unpack j xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [trim];cases eq:trim as with
    | nil =>
      simp only [eq,unpack] at ih
      by_cases h:a=0 <;> simp [h,unpack,bit,←ih]
    | cons b bs => simp [eq,unpack,←ih]

private theorem unpack_gate (j p : Nat) (xs : List Nat) :
    unpack j (xs.map (fun a=>a &&& p))=bit j p*unpack j xs := by
  induction xs with
  | nil => simp [unpack]
  | cons a as ih =>
    simp only [List.map_cons, unpack, ih]
    unfold bit
    rw [Nat.testBit_and]
    cases p.testBit j <;> simp

def pstep : List Nat → List Nat
  | [] => []
  | p::xs => trim (padd p xs ((p::xs).map (fun a=>a &&& p)))

def scalarStep (x : Nat) : Nat := if x%2=0 then x/2 else (3*x+1)/2

private theorem step_bits (u : Nat) (p : Bool) :
    p.toNat+u+p.toNat*(p.toNat+2*u)=scalarStep (p.toNat+2*u) := by
  cases p <;> simp [scalarStep] <;> omega

theorem step_spec (j : Nat) (xs : List Nat) : unpack j (pstep xs)=scalarStep (unpack j xs) := by
  cases xs with
  | nil => simp [pstep,unpack,scalarStep]
  | cons p xs =>
    rw [pstep,trim_spec,add_spec,unpack_gate]
    exact step_bits (unpack j xs) (p.testBit j)

def scalarIter : Nat → Nat → Nat
  | 0,x=>x
  | t+1,x=>scalarIter t (scalarStep x)

theorem iter_add (s t x : Nat) :
    scalarIter (s+t) x=scalarIter t (scalarIter s x) := by
  induction s generalizing x with
  | zero => simp [scalarIter]
  | succ s ih => rw [Nat.succ_add];exact ih (scalarStep x)

def orAll : List Nat → Nat
  | []=>0
  | a::xs=>a ||| orAll xs
theorem orAll_spec (j : Nat) (xs : List Nat) : (orAll xs).testBit j=false ↔ unpack j xs=0 := by
  induction xs with
  | nil => simp [unpack,orAll]
  | cons a as ih =>
    simp only [unpack,orAll,Nat.testBit_or,Bool.or_eq_false_iff]
    rw [ih]
    unfold bit
    cases a.testBit j <;> simp <;> omega

theorem unpack_above (j h : Nat) (xs : List Nat) :
    unpack j xs < 2^h ↔ unpack j (xs.drop h)=0 := by
  induction h generalizing xs with
  | zero => simp
  | succ h ih =>
    cases xs with
    | nil => simp [unpack,Nat.two_pow_pos]
    | cons x xs =>
      change bit j x+2*unpack j xs<2^(h+1) ↔ unpack j (xs.drop h)=0
      rw [←ih,Nat.pow_succ]
      unfold bit;cases x.testBit j <;> simp <;> omega

def retain (h : Nat) (xs : List Nat) : List Nat :=
  trim (xs.map (fun a=>a &&& orAll (xs.drop h)))

theorem retain_spec (j h : Nat) (xs : List Nat) :
    unpack j (retain h xs) = if unpack j xs<2^h then 0 else unpack j xs := by
  rw [retain,trim_spec,unpack_gate]
  unfold bit
  have f: (orAll (xs.drop h)).testBit j=false ↔ unpack j xs<2^h :=
    (orAll_spec ..).trans (unpack_above ..).symm
  cases e:(orAll (xs.drop h)).testBit j with
  | false => simp [f.mp e]
  | true =>
    have no:¬unpack j xs<2^h:=by
      intro h;have z:=f.mpr h;rw [e] at z;contradiction
    simp [no]

def replay (h : Nat) : Nat → List Nat → List Nat
  | 0,xs => retain h xs
  | t+1,xs => replay h t (retain h (pstep xs))

theorem replay_sound (h t j : Nat) (xs : List Nat) (gone : replay h t xs=[]) :
    ∃s≤t,scalarIter s (unpack j xs)<2^h := by
  induction t generalizing xs with
  | zero =>
    refine ⟨0,Nat.le_refl _,?_⟩
    have z:=congrArg (unpack j) gone
    simp only [replay,retain_spec,unpack] at z
    by_cases lo:unpack j xs<2^h
    · exact lo
    · rw [if_neg lo] at z
      exact (lo (z ▸ Nat.two_pow_pos h)).elim
  | succ t ih =>
    have gone':replay h t (retain h (pstep xs))=[] := gone
    by_cases lo:unpack j (pstep xs)<2^h
    · exact ⟨1,by omega,by simpa [scalarIter,step_spec] using lo⟩
    · obtain ⟨s,sb,low⟩:=ih _ gone'
      rw [retain_spec,if_neg lo,step_spec] at low
      exact ⟨s+1,by omega,low⟩
end CollatzLib.CycleShape.Packed
