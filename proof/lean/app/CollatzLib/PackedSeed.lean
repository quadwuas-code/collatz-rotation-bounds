import CollatzLib.PackedBits
namespace CollatzLib.CycleShape.Packed
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def ones (d : Nat) : Nat := 2^(2^d)-1

def twice (d a : Nat) : Nat :=
    let b:=a &&& ones d
    b ||| (b <<< (2^d))

def lows : Nat → List Nat
  | 0=>[]
  | d+1=>(lows d).map (twice d) ++ [ones d <<< (2^d)]

def highs (d : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, n => (if n%2=0 then 0 else ones d)::highs d k (n/2)

theorem unpack_append (i : Nat) (xs ys : List Nat) :
    unpack i (xs++ys)=unpack i xs+2^xs.length*unpack i ys := by
  induction xs with
  | nil=>simp [unpack]
  | cons a as ih =>
    simp only [unpack,List.cons_append,List.length_cons,ih,Nat.pow_succ]
    grind

theorem lows_len (d : Nat) : (lows d).length=d := by
  induction d with
  | zero=>rfl
  | succ d ih=>simp [lows,ih]

theorem highs_len (d h n : Nat) : (highs d h n).length=h := by
  induction h generalizing n with
  | zero=>rfl
  | succ k ih=>simp [highs,ih]

private theorem one_wrap {i n:Nat}(lo:n≤i)(hi:i<n+n):i%n=i-n:=by
  have rem:i-n<n:=by omega
  calc
    i%n=(n+(i-n))%n:=congrArg (·%n) (by omega)
    _=(i-n)%n:=Nat.add_mod_left _ _
    _=i-n:=Nat.mod_eq_of_lt rem

private theorem twice_bit (d a i : Nat) (hi:i<2^(d+1)) :
    (twice d a).testBit i=a.testBit (i%(2^d)) := by
  have hi' : i<2^d+2^d := by rw [Nat.pow_succ] at hi;omega
  by_cases lo:i<2^d
  · have nd:¬i≥2^d:=by omega
    simp [twice,Nat.testBit_shiftLeft,ones,Nat.testBit_two_pow_sub_one,lo,nd,Nat.mod_eq_of_lt lo]
  · have ge:i≥2^d:=by omega
    have rem:i-2^d<2^d:=by omega
    have md:i%2^d=i-2^d:=one_wrap ge hi'
    simp [twice,Nat.testBit_shiftLeft,ones,Nat.testBit_two_pow_sub_one,lo,ge,rem,md]

private theorem twice_unpack (d i : Nat) (xs : List Nat) (hi:i<2^(d+1)) :
    unpack i (xs.map (twice d))=unpack (i%2^d) xs:=by
  induction xs with
  | nil=>rfl
  | cons a as ih=>simp [unpack,ih,bit, twice_bit d a i hi]

theorem unpack_lows (d i : Nat) (hi:i<2^d) : unpack i (lows d)=i := by
  induction d generalizing i with
  | zero=>simp [lows,unpack];omega
  | succ d ih =>
    have tp:0<2^d:=Nat.two_pow_pos _
    rw [lows,unpack_append,twice_unpack d i _ hi,ih _ (Nat.mod_lt _ tp),List.length_map,lows_len]
    have hi' : i<2^d+2^d := by rw [Nat.pow_succ] at hi;omega
    by_cases lo:i<2^d
    · have nd:¬i≥2^d:=by omega
      simp [unpack,bit,Nat.testBit_shiftLeft,nd,Nat.mod_eq_of_lt lo]
    · have ge:i≥2^d:=by omega
      have rem:i-2^d<2^d:=by omega
      simp [unpack,bit,Nat.testBit_shiftLeft,ge,ones,Nat.testBit_two_pow_sub_one,rem]
      have q : i%2^d=i-2^d := one_wrap ge hi'
      rw [q]
      omega

theorem unpack_highs (d h n i : Nat) (hi:i<2^d) :
    unpack i (highs d h n)=n%2^h := by
  induction h generalizing n with
  | zero=>simp [highs,unpack,Nat.mod_one]
  | succ h ih =>
    rw [highs,unpack,ih]
    have mb:(ones d).testBit i=true:=by simp [ones,Nat.testBit_two_pow_sub_one,hi]
    rw [Nat.pow_succ,Nat.mul_comm (2^h)]
    have align := Nat.mod_add_div (n%(2*2^h)) 2
    rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at align
    by_cases e:n%2=0 <;> simp [e,bit,mb] <;> omega

def seed (d h b : Nat) : List Nat := lows d ++ highs d (h+1) b
def stripe (d h b r : Nat) : List Nat := highs d 8 r ++ seed d h b

theorem unpack_seed {d h b i:Nat} (ip:i<2^d)(bp:b<2^(h+1)):
    unpack i (seed d h b)=i+2^d*b := by
  rw [seed,unpack_append,unpack_lows _ _ ip,unpack_highs _ _ _ _ ip,lows_len,Nat.mod_eq_of_lt bp]

theorem unpack_stripe {d h b i r:Nat} (ip:i<2^d)(bp:b<2^(h+1))(rp:r<256):
    unpack i (stripe d h b r)=r+256*(i+2^d*b):=by
  rw [stripe,unpack_append,highs_len,unpack_seed ip bp,unpack_highs _ _ _ _ ip,Nat.mod_eq_of_lt rp]
end CollatzLib.CycleShape.Packed
