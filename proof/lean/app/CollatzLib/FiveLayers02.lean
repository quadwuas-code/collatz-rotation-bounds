import CollatzLib.FiveRunFast
import CollatzLib.FiveRunEval
namespace CollatzLib.CycleShape.FiveRuns
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem linear016 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h0:0≤1*x 0)
    (h6:0≤1*x 6)
    (h7:0≤1*x 7)
    (h8:0≤1*x 8)
    (h9:0≤1*x 9)
    (h15:0≤1*x 15)
    (h16:0≤1*x 16)
    (h17:0≤1*x 17)
    (h18:0≤1*x 18)
    (h19:0≤1*x 19)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 0+1*x 5+1*x 6+1*x 22 - 1*x 10 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 18 - 1*x 19)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h58:0≤1*x 1+1*x 2+1*x 3+1*x 4+1000*x 10+2000*x 21+2000*x 22+1000*x 24 - 1999*x 0 - 2000*x 5)
    (h59:0≤1*x 2+1*x 3+1*x 4+2000*x 10+2000*x 21+2000*x 22+1000*x 23 - 1999*x 0 - 999*x 1 - 2000*x 5 - 1000*x 6 - 1000*x 15)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 1000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 16 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 25):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h19,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h18,h19,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h19,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h7,h8,h9,h17,h18,h19,h24,h25,h28,h29,h30,h34,h40,h44,h48,h52,h71,h82,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h19,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h59,h71,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h18,h19,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h59,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h7,h8,h9,h17,h18,h19,h24,h25,h28,h29,h30,h34,h40,h44,h48,h52,h71,h79,h82,b0,b1,b2]
def case016:Pattern:=⟨[0,0,0,1,1],1⟩
theorem bridge016 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case016,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case016 j).1 x ∨ 0≤val (choice case016 j).2 x):∃v∈priceRows case016,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case016,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear016 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 0 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 18 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 19 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 58 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 59 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case016,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear017 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h0:0≤1*x 0)
    (h1:0≤1*x 1)
    (h6:0≤1*x 6)
    (h8:0≤1*x 8)
    (h9:0≤1*x 9)
    (h15:0≤1*x 15)
    (h16:0≤1*x 16)
    (h17:0≤1*x 17)
    (h18:0≤1*x 18)
    (h19:0≤1*x 19)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 0+1*x 1+1*x 5+1*x 6+1*x 7+1*x 22 - 1*x 10 - 1*x 11 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 18 - 1*x 19)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h42:0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 5)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h58:0≤1*x 1+1*x 2+1*x 3+1*x 4+1000*x 10+2000*x 21+2000*x 22+1000*x 24 - 1999*x 0 - 2000*x 5)
    (h59:0≤1*x 2+1*x 3+1*x 4+2000*x 10+2000*x 21+2000*x 22+1000*x 23 - 1999*x 0 - 999*x 1 - 2000*x 5 - 1000*x 6 - 1000*x 15)
    (h65:0≤1*x 3+1*x 4+2000*x 10+2000*x 11+2000*x 21+2000*x 22+1000*x 24 - 1999*x 0 - 1999*x 1 - 999*x 2 - 2000*x 5 - 2000*x 6 - 1000*x 7 - 1000*x 16)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 1000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 16 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 25):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h8,h9,h15,h16,h17,h18,h19,h23,h25,h28,h29,h30,h34,h36,h42,h44,h48,h52,h58,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h6,h8,h9,h15,h17,h18,h19,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h1,h6,h8,h9,h15,h16,h17,h18,h19,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h65,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h6,h8,h9,h17,h18,h19,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h79,h82,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h8,h9,h15,h16,h17,h18,h19,h23,h25,h28,h29,h30,h34,h36,h42,h44,h48,h52,h59,h71,h82,b0,b2]
      · linarith only [period,h0,h6,h8,h9,h15,h17,h18,h19,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h79,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h8,h9,h15,h16,h17,h18,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h65,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h6,h8,h9,h17,h18,h19,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h79,h82,b0,b1,b2]
def case017:Pattern:=⟨[0,0,0,1,1],2⟩
theorem bridge017 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case017,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case017 j).1 x ∨ 0≤val (choice case017 j).2 x):∃v∈priceRows case017,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case017,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear017 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 0 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 1 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 18 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 19 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 42 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 58 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 59 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 65 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case017,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear018 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h2:0≤1*x 2)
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
    (h30:0≤1*x 0+1*x 1+1*x 2+1*x 5+1*x 6+1*x 7+1*x 8+1*x 22 - 1*x 10 - 1*x 11 - 1*x 12 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 18 - 1*x 19)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h53:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 15 - 1*x 16 - 1*x 17)
    (h55:0≤1*x 1+1*x 2+1*x 3+1*x 4+1000*x 10+2000*x 20+2000*x 22+1000*x 24 - 1999*x 0 - 2000*x 5 - 2000*x 15)
    (h56:0≤1*x 2+1*x 3+1*x 4+2000*x 10+2000*x 20+2000*x 22+1000*x 23 - 1999*x 0 - 999*x 1 - 2000*x 5 - 1000*x 6 - 2000*x 15)
    (h68:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 20+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 15 - 2000*x 16 - 2000*x 17)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 1000*x 17)
    (h74:0≤2000*x 10+2000*x 11+2000*x 12+2000*x 13+2000*x 20+2000*x 22+1000*x 26 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 1999*x 3 - 999*x 4 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 2000*x 8 - 1000*x 9 - 2000*x 15 - 2000*x 16 - 2000*x 17 - 1000*x 18)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 16 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 25)
    (or3:0≤1*x 10+1*x 11+1*x 12+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 15 - 1*x 16 - 1*x 17 - 1*x 26 ∨ 0≤1*x 10+1*x 11+1*x 12+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 26):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h18,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,h82,b0,b1,b2]
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h18,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h68,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h18,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h68,h71,h79,b0,b1,b2]
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h18,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h56,h68,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h18,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h55,h68,h79,b0,b1,b2]
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h18,h19,h23,h28,h29,h30,h34,h36,h40,h44,h48,h52,h53,h55,h68,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h18,h19,h23,h28,h29,h30,h34,h36,h40,h44,h48,h52,h53,h55,h68,h79,b0,b1,b2]
      · rcases or3 with b3|b3
        · linarith only [period,h6,h7,h9,h15,h16,h17,h18,h23,h24,h25,h26,h28,h29,h30,h36,h40,h48,h53,h74,b0,b1,b2,b3]
        · linarith only [period,h6,h7,h9,h15,h16,h17,h18,h23,h24,h25,h26,h28,h29,h30,h36,h40,h48,h53,h74,b0,b1,b2,b3]
def case018:Pattern:=⟨[0,0,0,1,1],3⟩
theorem bridge018 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case018,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case018 j).1 x ∨ 0≤val (choice case018 j).2 x):∃v∈priceRows case018,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case018,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear018 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 2 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 18 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 19 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 26 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 53 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 55 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 56 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 68 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 74 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 3 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case018,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear019 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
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
    (h30:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 5+1*x 6+1*x 7+1*x 8+1*x 9+1*x 18+1*x 22 - 1*x 10 - 1*x 11 - 1*x 12 - 1*x 13 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 18 - 1*x 19)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h52:0≤27*x 4 - 17*x 14)
    (h68:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 20+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 15 - 2000*x 16 - 2000*x 17)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 1000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 16 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 25):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h71,h79,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h15,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h71,h79,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h71,h79,b0,b1,b2]
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
def case019:Pattern:=⟨[0,0,0,1,1],4⟩
theorem bridge019 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case019,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case019 j).1 x ∨ 0≤val (choice case019 j).2 x):∃v∈priceRows case019,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case019,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear019 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 5 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 19 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 68 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case019,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear020 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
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
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 17)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 16 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 25):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
def case020:Pattern:=⟨[0,0,1,0,0],0⟩
theorem bridge020 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case020,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case020 j).1 x ∨ 0≤val (choice case020 j).2 x):∃v∈priceRows case020,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case020,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear020 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case020,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear021 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h0:0≤1*x 0)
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
    (h30:0≤1*x 0+1*x 5+1*x 6+1*x 22 - 1*x 10 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 17)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h58:0≤1*x 1+1*x 2+1*x 3+1*x 4+1000*x 10+2000*x 21+2000*x 22+1000*x 24 - 1999*x 0 - 2000*x 5)
    (h59:0≤1*x 2+1*x 3+1*x 4+2000*x 10+2000*x 21+2000*x 22+1000*x 23 - 1999*x 0 - 999*x 1 - 2000*x 5 - 1000*x 6 - 1000*x 15)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 16 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 25):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h7,h8,h9,h17,h24,h25,h28,h29,h30,h34,h40,h44,h48,h52,h71,h82,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h59,h71,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h59,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h7,h8,h9,h17,h24,h25,h28,h29,h30,h34,h40,h44,h48,h52,h71,h79,h82,b0,b1,b2]
def case021:Pattern:=⟨[0,0,1,0,0],1⟩
theorem bridge021 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case021,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case021 j).1 x ∨ 0≤val (choice case021 j).2 x):∃v∈priceRows case021,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case021,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear021 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 0 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 58 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 59 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case021,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear022 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h0:0≤1*x 0)
    (h1:0≤1*x 1)
    (h6:0≤1*x 6)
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
    (h30:0≤1*x 0+1*x 1+1*x 5+1*x 6+1*x 7+1*x 22 - 1*x 10 - 1*x 11 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 17)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h42:0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 5)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h58:0≤1*x 1+1*x 2+1*x 3+1*x 4+1000*x 10+2000*x 21+2000*x 22+1000*x 24 - 1999*x 0 - 2000*x 5)
    (h59:0≤1*x 2+1*x 3+1*x 4+2000*x 10+2000*x 21+2000*x 22+1000*x 23 - 1999*x 0 - 999*x 1 - 2000*x 5 - 1000*x 6 - 1000*x 15)
    (h65:0≤1*x 3+1*x 4+2000*x 10+2000*x 11+2000*x 21+2000*x 22+1000*x 24 - 1999*x 0 - 1999*x 1 - 999*x 2 - 2000*x 5 - 2000*x 6 - 1000*x 7 - 1000*x 16)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 16 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 25):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h8,h9,h15,h16,h17,h23,h25,h28,h29,h30,h34,h36,h42,h44,h48,h52,h58,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h6,h8,h9,h15,h17,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h1,h6,h8,h9,h15,h16,h17,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h65,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h6,h8,h9,h17,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h79,h82,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h8,h9,h15,h16,h17,h23,h25,h28,h29,h30,h34,h36,h42,h44,h48,h52,h59,h71,h82,b0,b2]
      · linarith only [period,h0,h6,h8,h9,h15,h17,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h79,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h8,h9,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h65,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h6,h8,h9,h17,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h79,h82,b0,b1,b2]
def case022:Pattern:=⟨[0,0,1,0,0],2⟩
theorem bridge022 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case022,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case022 j).1 x ∨ 0≤val (choice case022 j).2 x):∃v∈priceRows case022,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case022,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear022 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 0 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 1 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 42 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 58 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 59 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 65 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case022,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear023 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h2:0≤1*x 2)
    (h5:0≤1*x 5)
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
    (h26:0≤1*x 26)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 0+1*x 1+1*x 2+1*x 5+1*x 6+1*x 7+1*x 8+1*x 17+1*x 22 - 1*x 10 - 1*x 11 - 1*x 12 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 17)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h55:0≤1*x 1+1*x 2+1*x 3+1*x 4+1000*x 10+2000*x 20+2000*x 22+1000*x 24 - 1999*x 0 - 2000*x 5 - 2000*x 15)
    (h56:0≤1*x 2+1*x 3+1*x 4+2000*x 10+2000*x 20+2000*x 22+1000*x 23 - 1999*x 0 - 999*x 1 - 2000*x 5 - 1000*x 6 - 2000*x 15)
    (h68:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 20+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 15 - 2000*x 16 - 1000*x 17)
    (h70:0≤1*x 3+1*x 4+2000*x 10+2000*x 11+1000*x 12+2000*x 21+2000*x 22+1000*x 26 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 2000*x 17)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 16 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 25)
    (or3:0≤1*x 10+1*x 11+1*x 12+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 15 - 1*x 16 - 1*x 26 ∨ 0≤1*x 10+1*x 11+1*x 12+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 17 - 1*x 26):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,h82,b0,b1,b2]
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h68,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h68,h71,h79,b0,b1,b2]
      · linarith only [period,h2,h6,h7,h9,h15,h16,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h56,h68,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h16,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h55,h68,h79,b0,b1,b2]
      · linarith only [period,h2,h5,h6,h7,h9,h15,h16,h23,h28,h29,h30,h34,h36,h40,h44,h48,h52,h55,h68,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h2,h5,h6,h7,h9,h15,h16,h23,h28,h29,h30,h34,h36,h40,h44,h48,h52,h55,h68,h79,b0,b1,b2]
      · rcases or3 with b3|b3
        · linarith only [period,h5,h6,h7,h8,h9,h15,h16,h23,h26,h28,h29,h30,h34,h36,h40,h44,h48,h52,h55,h70,h79,b0,b1,b3]
        · linarith only [period,h5,h6,h7,h9,h24,h25,h26,h28,h29,h30,h34,h36,h40,h48,h52,h79,b0,b1,b2,b3]
def case023:Pattern:=⟨[0,0,1,0,0],3⟩
theorem bridge023 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case023,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case023 j).1 x ∨ 0≤val (choice case023 j).2 x):∃v∈priceRows case023,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case023,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear023 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 2 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 5 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 26 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 55 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 56 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 68 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 70 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 3 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case023,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
end CollatzLib.CycleShape.FiveRuns
