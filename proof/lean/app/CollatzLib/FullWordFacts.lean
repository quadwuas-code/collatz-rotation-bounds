import CollatzLib.RowRankFacts
import CollatzLib.PackedPairedGate28
import CollatzLib.Slope40
namespace CollatzLib.CycleShape.RankCost
open Collatz Packed
private theorem raw_odd (k n:Nat):rawOddCount k n=oddSteps (trace k n):=by
  induction k generalizing n with
  | zero=>rfl
  | succ k ih=>
    by_cases h:n%2=0
    · simp [rawOddCount,pOdd,trace,oddSteps,h,ih]
    · simp [rawOddCount,pOdd,trace,oddSteps,h,ih,Nat.add_comm]

theorem full_facts {A:Nat}(w:RowReturn A)(odd:w.n%2=1)(minimum:∀j,w.n ≤ iterate j w.n):
    ClockFacts (A*w.g) (w.B*w.g) w.n ∧ 47468≤A*w.g:=by
  let a0:=A*w.g;let b0:=w.B*w.g
  have a:oddSteps (trace w.k w.n)=a0:=w.odd
  have b:halves (trace w.k w.n)=b0:=w.half
  obtain ⟨ap,back,time,_⟩:=first_raw_hops odd w.hk w.ret w.first
  rw [a] at ap back time;rw [b] at time
  obtain ⟨short,ct,_,_⟩:=hop_bridge a0 w.n odd
  rw [time,back] at short;rw [time] at ct
  have len:=count_length w.k w.n;rw [a,b] at len
  have gap:=pow_gap w.hn w.hk w.ret;rw [a,b] at gap
  have below:a0<b0:=by
    by_contra! le
    have z:2^b0≤(3:Nat)^a0:=(Nat.pow_le_pow_right (by decide) le).trans (Nat.pow_le_pow_left (by decide) _)
    omega
  have above:b0≤2*a0:=by
    have c:=minimum_bound (m:=1) w.hn w.ret (fun j _=>iter_pos j w.hn)
    rw [a,b,one_pow,Nat.mul_one] at c
    change 2^b0≤4^a0 at c
    have eu:(4:Nat)^a0=2^(2*a0):=by rw [pow_mul (2:Nat) 2 a0]; rfl
    rw [eu] at c;exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp c
  have near:2^b0≤2*3^a0:=by
    have f:=primitive_single_exponent w.hn w.hk w.ret w.ns w.first;rw [a,b] at f
    rw [f];unfold firstHalf;rw [pow_succ,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_left 2 (Nat.log2_self_le (by positivity))
  have floor (z:Nat)(old:z∈w.odds):w.n≤z:=by
    obtain ⟨j,_,eq,_⟩:=oddValues_mem (List.mem_toFinset.mp old);exact eq ▸ minimum j
  have cap: w.n≤2^(157*(A.log2+1)+630):=(PolynomialRows.bounds w Nat.lt_log2_self.le w.hn floor).1
  have Alow:A≤a0:=Nat.le_mul_of_pos_right _ w.hg
  have logs:A.log2≤a0.log2:=by
    by_cases az:A=0
    · simp [az]
    · exact (Nat.le_log2 ap.ne').mpr ((Nat.log2_self_le az).trans Alow)
  have low:=paired_total_count_floor_28 w.hk w.hn w.ret w.ns;rw [raw_odd,a] at low
  refine ⟨⟨ap,below,above,short,?_,time,ct,gap,near,?_⟩,low⟩
  · intro s sp sb ee
    have u:=shortCount_mono w.n sb.le;rw [ct] at u
    exact w.first _ (by omega) (by omega) ((raw_short_exact s w.n).trans ee)
  · have c:=cap.trans (Nat.pow_le_pow_right (by decide:0<2) (show 157*(A.log2+1)+630≤157*(a0.log2+1)+630 by omega))
    rw [show 157*(a0.log2+1)+631=(157*(a0.log2+1)+630)+1 by omega,pow_succ];omega

theorem floor40_from_short_row {a b m:Nat}(clk:ClockFacts a b m)(odd:m%2=1)
    (floor:∀j,m≤ hopIter j m)(small:a<10781274):m<2^40:=by
  classical
  let P:=fun s=>3^s<2^hopTime s m
  have pa:P a:=by dsimp [P];rw [clk.time];exact clk.gap
  have ex:∃s,P s:=⟨a,pa⟩
  let s:=Nat.find ex
  have sa:s≤a:=Nat.find_min' ex pa
  have early:∀j<s,2^hopTime j m≤3^j:=by intro j js;exact Nat.le_of_not_gt (Nat.find_min ex js)
  have contract:P s:=Nat.find_spec ex
  have sp:0<s:=by
    by_contra! z;change 3^s<2^hopTime s m at contract;rw [show s=0 by omega] at contract;norm_num [hopTime] at contract
  by_contra! big
  exact (Nat.not_lt_of_ge (floor s)) (TurnSpread.Slope40.first_coefficient_is_true_descent odd sp (sa.trans_lt small) big early contract)
end CollatzLib.CycleShape.RankCost
