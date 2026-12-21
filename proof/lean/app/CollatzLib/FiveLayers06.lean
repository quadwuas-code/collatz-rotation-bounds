import CollatzLib.FiveRunFast
import CollatzLib.FiveRunEval
namespace CollatzLib.CycleShape.FiveRuns
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem linear048 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h2:0≤1*x 2)
    (h4:0≤1*x 4)
    (h5:0≤1*x 5)
    (h6:0≤1*x 6)
    (h7:0≤1*x 7)
    (h9:0≤1*x 9)
    (h15:0≤1*x 15)
    (h16:0≤1*x 16)
    (h17:0≤1*x 17)
    (h18:0≤1*x 18)
    (h19:0≤1*x 19)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h26:0≤1*x 26)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 0+1*x 1+1*x 2+1*x 5+1*x 6+1*x 7+1*x 8+1*x 16+1*x 22 - 1*x 10 - 1*x 11 - 1*x 12 - 1*x 21)
    (h31:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+1*x 5+1*x 6+1*x 7+1*x 8+1*x 9+1*x 15+1*x 17+1*x 18 - 1*x 10 - 1*x 11 - 1*x 12 - 1*x 13 - 1*x 14)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 16 - 1*x 19)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h53:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 15 - 1*x 17 - 1*x 18)
    (h55:0≤1*x 1+1*x 2+1*x 3+1*x 4+1000*x 10+2000*x 20+2000*x 22+1000*x 24 - 1999*x 0 - 2000*x 5 - 2000*x 15)
    (h56:0≤1*x 2+1*x 3+1*x 4+2000*x 10+2000*x 20+2000*x 22+1000*x 23 - 1999*x 0 - 999*x 1 - 2000*x 5 - 1000*x 6 - 2000*x 15)
    (h64:0≤1*x 2+1*x 3+1*x 4+2000*x 10+1000*x 11+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 2000*x 5 - 2000*x 6 - 2000*x 16)
    (h68:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 20+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 15 - 2000*x 17)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 16 - 1000*x 17)
    (h74:0≤2000*x 10+2000*x 11+2000*x 12+2000*x 13+2000*x 20+2000*x 22+1000*x 26 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 1999*x 3 - 999*x 4 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 2000*x 8 - 1000*x 9 - 2000*x 15 - 2000*x 17 - 2000*x 18)
    (h77:0≤2000*x 10+2000*x 11+2000*x 12+2000*x 13+2000*x 21+2000*x 22+1000*x 26 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 1999*x 3 - 999*x 4 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 2000*x 8 - 1000*x 9 - 2000*x 16 - 1000*x 18)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 16 - 1*x 25)
    (or3:0≤1*x 10+1*x 11+1*x 12+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 15 - 1*x 17 - 1*x 26 ∨ 0≤1*x 10+1*x 11+1*x 12+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 16 - 1*x 26):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,h82,b0,b1,b2]
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h68,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h17,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h56,h68,h71,h79,b0,b1,b2]
      · linarith only [period,h2,h6,h7,h9,h15,h17,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h56,h68,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h17,h19,h23,h28,h29,h30,h31,h34,h36,h40,h44,h48,h52,h53,h55,h68,h71,h79,b0,b1,b2]
      · linarith only [period,h2,h6,h7,h9,h15,h17,h19,h23,h28,h29,h30,h31,h34,h36,h40,h44,h48,h52,h53,h55,h68,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · rcases or3 with b3|b3
        · linarith only [period,h4,h5,h6,h7,h9,h15,h17,h19,h23,h26,h28,h29,h30,h31,h34,h36,h40,h48,h52,h55,h64,h77,b0,b1,b2,b3]
        · linarith only [period,h5,h6,h7,h9,h15,h19,h23,h24,h25,h26,h28,h29,h30,h31,h34,h36,h40,h48,h52,h74,b0,b1,b2,b3]
      · rcases or3 with b3|b3
        · linarith only [period,h5,h6,h7,h9,h15,h17,h19,h23,h26,h28,h29,h30,h31,h34,h36,h40,h48,h52,h55,h64,h74,h77,b0,b1,b2,b3]
        · linarith only [period,h5,h6,h7,h9,h15,h17,h18,h19,h23,h24,h25,h26,h28,h29,h30,h31,h34,h36,h40,h48,h52,h74,b0,b1,b2,b3]
def case048:Pattern:=⟨[0,1,0,0,1],3⟩
theorem bridge048 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case048,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case048 j).1 x ∨ 0≤val (choice case048 j).2 x):∃v∈priceRows case048,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case048,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear048 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 2 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 4 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 5 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 18 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 19 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 26 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 31 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 53 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 55 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 56 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 64 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 68 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 74 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 77 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 3 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case048,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear049 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h5:0≤1*x 5)
    (h6:0≤1*x 6)
    (h7:0≤1*x 7)
    (h8:0≤1*x 8)
    (h15:0≤1*x 15)
    (h16:0≤1*x 16)
    (h17:0≤1*x 17)
    (h19:0≤1*x 19)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 5+1*x 6+1*x 7+1*x 8+1*x 9+1*x 16+1*x 22 - 1*x 10 - 1*x 11 - 1*x 12 - 1*x 13 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 16 - 1*x 19)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h52:0≤27*x 4 - 17*x 14)
    (h68:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 20+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 15 - 2000*x 17)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 16 - 1000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 16 - 1*x 25):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h71,h79,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h71,h79,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h71,h79,b0,b1,b2]
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h5,h6,h7,h8,h15,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h5,h6,h7,h8,h15,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
def case049:Pattern:=⟨[0,1,0,0,1],4⟩
theorem bridge049 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case049,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case049 j).1 x ∨ 0≤val (choice case049 j).2 x):∃v∈priceRows case049,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case049,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear049 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 5 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 19 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 68 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case049,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear050 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h6:0≤1*x 6)
    (h7:0≤1*x 7)
    (h8:0≤1*x 8)
    (h9:0≤1*x 9)
    (h15:0≤1*x 15)
    (h16:0≤1*x 16)
    (h17:0≤1*x 17)
    (h18:0≤1*x 18)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 5+1*x 22 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 16 - 1*x 18)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 16 - 1000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 16 - 1*x 25):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
def case050:Pattern:=⟨[0,1,0,1,0],0⟩
theorem bridge050 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case050,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case050 j).1 x ∨ 0≤val (choice case050 j).2 x):∃v∈priceRows case050,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case050,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear050 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 18 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case050,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear051 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h0:0≤1*x 0)
    (h6:0≤1*x 6)
    (h7:0≤1*x 7)
    (h8:0≤1*x 8)
    (h9:0≤1*x 9)
    (h15:0≤1*x 15)
    (h16:0≤1*x 16)
    (h17:0≤1*x 17)
    (h18:0≤1*x 18)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 0+1*x 5+1*x 6+1*x 22 - 1*x 10 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 16 - 1*x 18)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h58:0≤1*x 1+1*x 2+1*x 3+1*x 4+1000*x 10+2000*x 21+2000*x 22+1000*x 24 - 1999*x 0 - 2000*x 5)
    (h59:0≤1*x 2+1*x 3+1*x 4+2000*x 10+2000*x 21+2000*x 22+1000*x 23 - 1999*x 0 - 999*x 1 - 2000*x 5 - 1000*x 6 - 1000*x 15)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 16 - 1000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 16 - 1*x 25):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h7,h8,h9,h16,h17,h18,h24,h25,h28,h29,h30,h34,h40,h44,h48,h52,h71,h82,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h59,h71,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h59,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h7,h8,h9,h16,h17,h18,h24,h25,h28,h29,h30,h34,h40,h44,h48,h52,h71,h79,h82,b0,b1,b2]
def case051:Pattern:=⟨[0,1,0,1,0],1⟩
theorem bridge051 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case051,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case051 j).1 x ∨ 0≤val (choice case051 j).2 x):∃v∈priceRows case051,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case051,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear051 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 0 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 18 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 58 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 59 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case051,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear052 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h0:0≤1*x 0)
    (h5:0≤1*x 5)
    (h6:0≤1*x 6)
    (h7:0≤1*x 7)
    (h8:0≤1*x 8)
    (h9:0≤1*x 9)
    (h15:0≤1*x 15)
    (h17:0≤1*x 17)
    (h18:0≤1*x 18)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 0+1*x 1+1*x 5+1*x 6+1*x 7+1*x 16+1*x 22 - 1*x 10 - 1*x 11 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 16 - 1*x 18)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h64:0≤1*x 2+1*x 3+1*x 4+2000*x 10+1000*x 11+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 2000*x 5 - 2000*x 6 - 2000*x 16)
    (h65:0≤1*x 3+1*x 4+2000*x 10+2000*x 11+2000*x 21+2000*x 22+1000*x 24 - 1999*x 0 - 1999*x 1 - 999*x 2 - 2000*x 5 - 2000*x 6 - 1000*x 7 - 2000*x 16)
    (h66:0≤1*x 2+1*x 3+1*x 4+1000*x 10+1000*x 11+1000*x 21+2000*x 22+1000*x 24+1000*x 25 - 999*x 0 - 999*x 1 - 1000*x 5 - 1000*x 6 - 2000*x 16)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 16 - 1000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 16 - 1*x 25):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h17,h18,h23,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h64,h71,h82,b0,b2]
      · linarith only [period,h0,h6,h8,h9,h15,h17,h18,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h17,h18,h23,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h65,h71,h79,h82,b0,b1,b2]
      · linarith only [period,h0,h6,h8,h9,h17,h18,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h79,h82,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h17,h18,h23,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h64,h66,h71,h79,b0,b1,b2]
      · linarith only [period,h0,h6,h8,h9,h15,h17,h18,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h79,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h5,h6,h7,h8,h9,h15,h17,h18,h23,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h64,h71,h79,b0,b2]
      · linarith only [period,h0,h6,h8,h9,h17,h18,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h79,h82,b0,b1,b2]
def case052:Pattern:=⟨[0,1,0,1,0],2⟩
theorem bridge052 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case052,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case052 j).1 x ∨ 0≤val (choice case052 j).2 x):∃v∈priceRows case052,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case052,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear052 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 0 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 5 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 18 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 64 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 65 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 66 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case052,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear053 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h2:0≤1*x 2)
    (h5:0≤1*x 5)
    (h6:0≤1*x 6)
    (h7:0≤1*x 7)
    (h9:0≤1*x 9)
    (h15:0≤1*x 15)
    (h16:0≤1*x 16)
    (h17:0≤1*x 17)
    (h18:0≤1*x 18)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h26:0≤1*x 26)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 0+1*x 1+1*x 2+1*x 5+1*x 6+1*x 7+1*x 8+1*x 16+1*x 22 - 1*x 10 - 1*x 11 - 1*x 12 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 16 - 1*x 18)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h55:0≤1*x 1+1*x 2+1*x 3+1*x 4+1000*x 10+2000*x 20+2000*x 22+1000*x 24 - 1999*x 0 - 2000*x 5 - 2000*x 15)
    (h56:0≤1*x 2+1*x 3+1*x 4+2000*x 10+2000*x 20+2000*x 22+1000*x 23 - 1999*x 0 - 999*x 1 - 2000*x 5 - 1000*x 6 - 2000*x 15)
    (h64:0≤1*x 2+1*x 3+1*x 4+2000*x 10+1000*x 11+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 2000*x 5 - 2000*x 6 - 2000*x 16)
    (h68:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 20+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 15 - 2000*x 17)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 16 - 1000*x 17)
    (h74:0≤2000*x 10+2000*x 11+2000*x 12+2000*x 13+2000*x 20+2000*x 22+1000*x 26 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 1999*x 3 - 999*x 4 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 2000*x 8 - 1000*x 9 - 2000*x 15 - 2000*x 17 - 1000*x 18)
    (h77:0≤2000*x 10+2000*x 11+2000*x 12+2000*x 13+2000*x 21+2000*x 22+1000*x 26 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 1999*x 3 - 999*x 4 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 2000*x 8 - 1000*x 9 - 2000*x 16 - 2000*x 18)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 16 - 1*x 25)
    (or3:0≤1*x 10+1*x 11+1*x 12+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 15 - 1*x 17 - 1*x 26 ∨ 0≤1*x 10+1*x 11+1*x 12+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 16 - 1*x 26):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h18,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,h82,b0,b1,b2]
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h18,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h68,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h17,h18,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h56,h68,h71,h79,b0,b1,b2]
      · linarith only [period,h2,h6,h7,h9,h15,h17,h18,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h56,h68,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h2,h5,h6,h7,h9,h15,h17,h18,h23,h28,h29,h30,h34,h36,h40,h44,h48,h52,h55,h68,h71,h79,b0,b1,b2]
      · linarith only [period,h2,h5,h6,h7,h9,h15,h17,h18,h23,h28,h29,h30,h34,h36,h40,h44,h48,h52,h55,h68,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · rcases or3 with b3|b3
        · linarith only [period,h2,h5,h6,h7,h9,h15,h17,h18,h23,h26,h28,h29,h30,h34,h36,h40,h48,h52,h55,h64,h79,b0,b1,b2,b3]
        · linarith only [period,h6,h7,h9,h15,h18,h23,h24,h25,h26,h28,h29,h30,h34,h36,h40,h48,h52,h77,h79,b0,b1,b2,b3]
      · rcases or3 with b3|b3
        · linarith only [period,h2,h6,h7,h9,h15,h17,h18,h23,h24,h26,h28,h29,h30,h34,h36,h40,h48,h52,h55,h64,h79,b0,b1,b2,b3]
        · linarith only [period,h5,h6,h7,h9,h15,h17,h18,h23,h24,h25,h26,h28,h29,h30,h34,h36,h40,h48,h52,h74,h79,b0,b1,b2,b3]
def case053:Pattern:=⟨[0,1,0,1,0],3⟩
theorem bridge053 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case053,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case053 j).1 x ∨ 0≤val (choice case053 j).2 x):∃v∈priceRows case053,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case053,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear053 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 2 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 5 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 18 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 26 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 55 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 56 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 64 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 68 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 74 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 77 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 3 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case053,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear054 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h5:0≤1*x 5)
    (h6:0≤1*x 6)
    (h7:0≤1*x 7)
    (h8:0≤1*x 8)
    (h15:0≤1*x 15)
    (h16:0≤1*x 16)
    (h17:0≤1*x 17)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 5+1*x 6+1*x 7+1*x 8+1*x 9+1*x 16+1*x 18+1*x 22 - 1*x 10 - 1*x 11 - 1*x 12 - 1*x 13 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 16 - 1*x 18)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h52:0≤27*x 4 - 17*x 14)
    (h68:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 20+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 15 - 2000*x 17)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 16 - 1000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 16 - 1*x 25):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h71,h79,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h71,h79,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h71,h79,b0,b1,b2]
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h5,h6,h7,h8,h15,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h5,h6,h7,h8,h15,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
def case054:Pattern:=⟨[0,1,0,1,0],4⟩
theorem bridge054 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case054,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case054 j).1 x ∨ 0≤val (choice case054 j).2 x):∃v∈priceRows case054,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case054,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear054 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 5 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 68 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case054,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear055 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h6:0≤1*x 6)
    (h7:0≤1*x 7)
    (h8:0≤1*x 8)
    (h9:0≤1*x 9)
    (h15:0≤1*x 15)
    (h16:0≤1*x 16)
    (h17:0≤1*x 17)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 5+1*x 22 - 1*x 21)
    (h32:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 15 - 1*x 17)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 16 - 1000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 16 - 1*x 25):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h32,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h32,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h32,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h32,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h32,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h32,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h32,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h32,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
def case055:Pattern:=⟨[0,1,0,1,1],0⟩
theorem bridge055 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case055,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case055 j).1 x ∨ 0≤val (choice case055 j).2 x):∃v∈priceRows case055,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case055,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear055 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 32 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case055,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
end CollatzLib.CycleShape.FiveRuns
