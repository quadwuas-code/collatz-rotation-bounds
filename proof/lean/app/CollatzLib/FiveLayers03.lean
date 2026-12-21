import CollatzLib.FiveRunFast
import CollatzLib.FiveRunEval
namespace CollatzLib.CycleShape.FiveRuns
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
theorem linear024 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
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
    (h30:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 5+1*x 6+1*x 7+1*x 8+1*x 9+1*x 17+1*x 22 - 1*x 10 - 1*x 11 - 1*x 12 - 1*x 13 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 17)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h52:0≤27*x 4 - 17*x 14)
    (h68:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 20+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 15 - 2000*x 16 - 1000*x 17)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 17)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 16 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 25):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h71,h79,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h15,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h71,h79,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h71,h79,b0,b1,b2]
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
      · linarith only [period,h5,h6,h7,h8,h15,h16,h17,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h52,h68,h79,b0,b1,b2]
def case024:Pattern:=⟨[0,0,1,0,0],4⟩
theorem bridge024 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case024,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case024 j).1 x ∨ 0≤val (choice case024 j).2 x):∃v∈priceRows case024,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case024,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear024 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 5 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 68 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case024,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear025 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h6:0≤1*x 6)
    (h7:0≤1*x 7)
    (h8:0≤1*x 8)
    (h9:0≤1*x 9)
    (h15:0≤1*x 15)
    (h16:0≤1*x 16)
    (h17:0≤1*x 17)
    (h19:0≤1*x 19)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 5+1*x 22 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 17 - 1*x 19)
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
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
def case025:Pattern:=⟨[0,0,1,0,1],0⟩
theorem bridge025 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case025,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case025 j).1 x ∨ 0≤val (choice case025 j).2 x):∃v∈priceRows case025,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case025,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear025 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 19 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case025,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear026 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h0:0≤1*x 0)
    (h6:0≤1*x 6)
    (h7:0≤1*x 7)
    (h8:0≤1*x 8)
    (h9:0≤1*x 9)
    (h15:0≤1*x 15)
    (h16:0≤1*x 16)
    (h17:0≤1*x 17)
    (h19:0≤1*x 19)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 0+1*x 5+1*x 6+1*x 22 - 1*x 10 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 17 - 1*x 19)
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
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h19,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h19,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h19,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h7,h8,h9,h17,h19,h24,h25,h28,h29,h30,h34,h40,h44,h48,h52,h71,h82,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h19,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h59,h71,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h19,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h59,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h7,h8,h9,h17,h19,h24,h25,h28,h29,h30,h34,h40,h44,h48,h52,h71,h79,h82,b0,b1,b2]
def case026:Pattern:=⟨[0,0,1,0,1],1⟩
theorem bridge026 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case026,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case026 j).1 x ∨ 0≤val (choice case026 j).2 x):∃v∈priceRows case026,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case026,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear026 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 0 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 19 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 58 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 59 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case026,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear027 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h0:0≤1*x 0)
    (h1:0≤1*x 1)
    (h6:0≤1*x 6)
    (h8:0≤1*x 8)
    (h9:0≤1*x 9)
    (h15:0≤1*x 15)
    (h16:0≤1*x 16)
    (h17:0≤1*x 17)
    (h19:0≤1*x 19)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 0+1*x 1+1*x 5+1*x 6+1*x 7+1*x 22 - 1*x 10 - 1*x 11 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 17 - 1*x 19)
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
      · linarith only [period,h6,h8,h9,h15,h16,h17,h19,h23,h25,h28,h29,h30,h34,h36,h42,h44,h48,h52,h58,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h6,h8,h9,h15,h17,h19,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h1,h6,h8,h9,h15,h16,h17,h19,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h65,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h6,h8,h9,h17,h19,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h79,h82,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h8,h9,h15,h16,h17,h19,h23,h25,h28,h29,h30,h34,h36,h42,h44,h48,h52,h59,h71,h82,b0,b2]
      · linarith only [period,h0,h6,h8,h9,h15,h17,h19,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h79,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h8,h9,h15,h16,h17,h19,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h65,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h6,h8,h9,h17,h19,h24,h25,h28,h29,h30,h34,h36,h44,h48,h52,h71,h79,h82,b0,b1,b2]
def case027:Pattern:=⟨[0,0,1,0,1],2⟩
theorem bridge027 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case027,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case027 j).1 x ∨ 0≤val (choice case027 j).2 x):∃v∈priceRows case027,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case027,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear027 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 0 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 1 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 19 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 42 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 58 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 59 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 65 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case027,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear028 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
    (h2:0≤1*x 2)
    (h4:0≤1*x 4)
    (h5:0≤1*x 5)
    (h6:0≤1*x 6)
    (h7:0≤1*x 7)
    (h9:0≤1*x 9)
    (h15:0≤1*x 15)
    (h16:0≤1*x 16)
    (h17:0≤1*x 17)
    (h19:0≤1*x 19)
    (h23:0≤1*x 23)
    (h24:0≤1*x 24)
    (h25:0≤1*x 25)
    (h26:0≤1*x 26)
    (h28:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4 - 1048576*x 22)
    (h29:0≤1*x 5+1*x 22 - 1*x 20)
    (h30:0≤1*x 0+1*x 1+1*x 2+1*x 5+1*x 6+1*x 7+1*x 8+1*x 17+1*x 22 - 1*x 10 - 1*x 11 - 1*x 12 - 1*x 21)
    (h31:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+1*x 5+1*x 6+1*x 7+1*x 8+1*x 9+1*x 15+1*x 16+1*x 18 - 1*x 10 - 1*x 11 - 1*x 12 - 1*x 13 - 1*x 14)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 17 - 1*x 19)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h48:0≤27*x 3 - 17*x 13)
    (h52:0≤27*x 4 - 17*x 14)
    (h53:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 15 - 1*x 16 - 1*x 18)
    (h55:0≤1*x 1+1*x 2+1*x 3+1*x 4+1000*x 10+2000*x 20+2000*x 22+1000*x 24 - 1999*x 0 - 2000*x 5 - 2000*x 15)
    (h56:0≤1*x 2+1*x 3+1*x 4+2000*x 10+2000*x 20+2000*x 22+1000*x 23 - 1999*x 0 - 999*x 1 - 2000*x 5 - 1000*x 6 - 2000*x 15)
    (h68:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 20+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 15 - 2000*x 16 - 1000*x 17)
    (h70:0≤1*x 3+1*x 4+2000*x 10+2000*x 11+1000*x 12+2000*x 21+2000*x 22+1000*x 26 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 2000*x 17)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 17)
    (h74:0≤2000*x 10+2000*x 11+2000*x 12+2000*x 13+2000*x 20+2000*x 22+1000*x 26 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 1999*x 3 - 999*x 4 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 2000*x 8 - 1000*x 9 - 2000*x 15 - 2000*x 16 - 2000*x 18)
    (h77:0≤2000*x 10+2000*x 11+2000*x 12+2000*x 13+2000*x 21+2000*x 22+1000*x 26 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 1999*x 3 - 999*x 4 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 2000*x 8 - 1000*x 9 - 2000*x 17 - 1000*x 18)
    (h79:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 20+2000*x 22+1000*x 23 - 1000*x 14)
    (h82:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 4+2000*x 21+2000*x 22+1000*x 23 - 1000*x 14)
    (or0:0≤1*x 20+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23 ∨ 0≤1*x 21+1*x 22 - 1*x 0 - 1*x 5 - 1*x 23)
    (or1:0≤1*x 10+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 15 - 1*x 24 ∨ 0≤1*x 10+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 5 - 1*x 6 - 1*x 24)
    (or2:0≤1*x 10+1*x 11+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 15 - 1*x 16 - 1*x 25 ∨ 0≤1*x 10+1*x 11+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 25)
    (or3:0≤1*x 10+1*x 11+1*x 12+1*x 20+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 15 - 1*x 16 - 1*x 26 ∨ 0≤1*x 10+1*x 11+1*x 12+1*x 21+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 17 - 1*x 26):False:=by
  rcases or0 with b0|b0
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,h82,b0,b1,b2]
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h68,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h16,h17,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h68,h71,h79,b0,b1,b2]
      · linarith only [period,h2,h6,h7,h9,h15,h16,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h56,h68,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h16,h19,h23,h24,h28,h29,h30,h34,h36,h40,h44,h48,h52,h55,h68,h79,b0,b1,b2]
      · linarith only [period,h2,h6,h7,h9,h15,h16,h19,h23,h28,h29,h30,h31,h34,h36,h40,h44,h48,h52,h53,h55,h68,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h2,h6,h7,h9,h15,h16,h19,h23,h28,h29,h30,h31,h34,h36,h40,h44,h48,h52,h53,h55,h68,h79,b0,b1,b2]
      · rcases or3 with b3|b3
        · linarith only [period,h4,h6,h7,h9,h15,h16,h19,h23,h25,h26,h28,h29,h30,h31,h34,h36,h40,h44,h48,h55,h70,h77,b0,b1,b2,b3]
        · linarith only [period,h5,h6,h7,h9,h19,h23,h24,h25,h26,h28,h29,h30,h31,h34,h36,h40,h48,h52,h74,b0,b1,b2,b3]
def case028:Pattern:=⟨[0,0,1,0,1],3⟩
theorem bridge028 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case028,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case028 j).1 x ∨ 0≤val (choice case028 j).2 x):∃v∈priceRows case028,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case028,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear028 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 2 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 4 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 5 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 19 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 26 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 31 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 53 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 55 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 56 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 68 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 70 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 74 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 77 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 3 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case028,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear029 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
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
    (h30:0≤1*x 0+1*x 1+1*x 2+1*x 3+1*x 5+1*x 6+1*x 7+1*x 8+1*x 9+1*x 17+1*x 22 - 1*x 10 - 1*x 11 - 1*x 12 - 1*x 13 - 1*x 21)
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 17 - 1*x 19)
    (h36:0≤27*x 0 - 17*x 10)
    (h40:0≤27*x 1 - 17*x 11)
    (h44:0≤27*x 2 - 17*x 12)
    (h52:0≤27*x 4 - 17*x 14)
    (h68:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 20+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 15 - 2000*x 16 - 1000*x 17)
    (h71:0≤1*x 4+2000*x 10+2000*x 11+2000*x 12+2000*x 21+2000*x 22+1000*x 25 - 1999*x 0 - 1999*x 1 - 1999*x 2 - 999*x 3 - 2000*x 5 - 2000*x 6 - 2000*x 7 - 1000*x 8 - 2000*x 17)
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
def case029:Pattern:=⟨[0,0,1,0,1],4⟩
theorem bridge029 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case029,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case029 j).1 x ∨ 0≤val (choice case029 j).2 x):∃v∈priceRows case029,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case029,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear029 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 5 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 19 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 68 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case029,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear030 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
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
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 17 - 1*x 18)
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
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h79,b0,b1,b2]
def case030:Pattern:=⟨[0,0,1,1,0],0⟩
theorem bridge030 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case030,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case030 j).1 x ∨ 0≤val (choice case030 j).2 x):∃v∈priceRows case030,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case030,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear030 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 18 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case030,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
theorem linear031 (x:Point)(period:0<1*x 0+1*x 1+1*x 2+1*x 3+1*x 4)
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
    (h34:0≤1*x 10+1*x 11+1*x 12+1*x 13+1*x 14+1*x 22 - 1*x 0 - 1*x 1 - 1*x 2 - 1*x 3 - 1*x 4 - 1*x 5 - 1*x 6 - 1*x 7 - 1*x 8 - 1*x 9 - 1*x 17 - 1*x 18)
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
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h18,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h58,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h7,h8,h9,h17,h18,h24,h25,h28,h29,h30,h34,h40,h44,h48,h52,h71,h82,b0,b1,b2]
  · rcases or1 with b1|b1
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h59,h71,h82,b0,b1,b2]
      · linarith only [period,h6,h7,h8,h9,h15,h17,h18,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h59,h71,h82,b0,b1,b2]
    · rcases or2 with b2|b2
      · linarith only [period,h6,h7,h8,h9,h15,h16,h17,h18,h23,h24,h25,h28,h29,h30,h34,h36,h40,h44,h48,h52,h71,h82,b0,b1,b2]
      · linarith only [period,h0,h7,h8,h9,h17,h18,h24,h25,h28,h29,h30,h34,h40,h44,h48,h52,h71,h79,h82,b0,b1,b2]
def case031:Pattern:=⟨[0,0,1,1,0],1⟩
theorem bridge031 {x:Point}(period:0<val lap x)(base:∀v∈coreRows case031,0≤val v x)
    (pick:∀j,j<5→0≤val (choice case031 j).1 x ∨ 0≤val (choice case031 j).2 x):∃v∈priceRows case031,val v x<0:=by
  by_contra! none
  have baseAll : ∀v∈rows case031,0≤val v x:=by
    intro v hv;rcases List.mem_append.mp hv with h|h;exact base v h;exact none v h
  apply linear031 x
  · convert period using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 0 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 6 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 7 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 8 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 9 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 15 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 16 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 17 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 18 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 23 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 24 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 25 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 28 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 29 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 30 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 34 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 36 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 40 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 44 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 48 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 52 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 58 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 59 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 71 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 79 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · convert in_rowAt baseAll 82 (by decide) using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 0 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 1 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
  · rcases pick 2 (by decide) with ht|ht
    · left;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
    · right;convert ht using 1 <;> norm_num [rowAt,choice,lap,L,E,R,F,phase,pay,side,jump,G,init,gap,case031,List.range_succ,val_add,val_sum,val_sub,val_scale,val_unit,val_zero] <;> ring
end CollatzLib.CycleShape.FiveRuns
