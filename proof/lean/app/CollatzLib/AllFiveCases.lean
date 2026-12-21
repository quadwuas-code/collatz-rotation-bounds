import CollatzLib.FiveLayers00
import CollatzLib.FiveLayers01
import CollatzLib.FiveLayers02
import CollatzLib.FiveLayers03
import CollatzLib.FiveLayers04
import CollatzLib.FiveLayers05
import CollatzLib.FiveLayers06
import CollatzLib.FiveLayers07
import CollatzLib.FiveLayers08
import CollatzLib.FiveLayers09
import CollatzLib.FiveLayers10
import CollatzLib.FiveLayers11
import CollatzLib.FiveLayers12
import CollatzLib.FiveLayers13
import CollatzLib.FiveLayers14
import CollatzLib.FiveLayers15
import CollatzLib.FiveLayers16
import CollatzLib.FiveLayers17
import CollatzLib.FiveLayers18
import CollatzLib.FiveLayers19
namespace CollatzLib.CycleShape.FiveRuns
set_option maxRecDepth 16000
set_option maxHeartbeats 1900000
private theorem five_entries {α:Type} (ls:List α)(sz:ls.length=5):∃a b c d e,ls=[a,b,c,d,e]:=by
  cases ls with
  | nil=>simp at sz
  | cons a t=>
    cases t with
    | nil=>simp at sz
    | cons b t=>
      cases t with
      | nil=>simp at sz
      | cons c t=>
        cases t with
        | nil=>simp at sz
        | cons d t=>
          cases t with
          | nil=>simp at sz
          | cons e t=>
            cases t with
            | nil=>exact ⟨_,_,_,_,_,rfl⟩
            | cons f tail=>simp at sz
/-- All signs and locations. No assumption concerning rotation order, relative exceptional amplitudes or the separations between the runs. -/
theorem five_run_price {s:Pattern}{x:Point}(len:s.signs.length=5)(binary:∀i∈s.signs,i≤1)(t5:s.tau<5)
    (period:0<val lap x)(base:∀v∈coreRows s,0≤val v x)
    (pick:∀j,j<5→0≤val (choice s j).1 x ∨ 0≤val (choice s j).2 x):∃v∈priceRows s,val v x<0:=by
  rcases s with ⟨ls,t⟩;obtain ⟨a,b,c,d,e,rfl⟩:=five_entries ls len
  change ∀i∈[a,b,c,d,e],i≤1 at binary;change t<5 at t5
  have a1:a=0 ∨ a=1:=by have z:=binary a (by simp);omega
  have b1:b=0 ∨ b=1:=by have z:=binary b (by simp);omega
  have c1:c=0 ∨ c=1:=by have z:=binary c (by simp);omega
  have d1:d=0 ∨ d=1:=by have z:=binary d (by simp);omega
  have e1:e=0 ∨ e=1:=by have z:=binary e (by simp);omega
  rcases a1 with rfl|rfl <;> rcases b1 with rfl|rfl <;> rcases c1 with rfl|rfl <;> rcases d1 with rfl|rfl <;> rcases e1 with rfl|rfl <;> interval_cases t
  · exact bridge000 period base pick
  · exact bridge001 period base pick
  · exact bridge002 period base pick
  · exact bridge003 period base pick
  · exact bridge004 period base pick
  · exact bridge005 period base pick
  · exact bridge006 period base pick
  · exact bridge007 period base pick
  · exact bridge008 period base pick
  · exact bridge009 period base pick
  · exact bridge010 period base pick
  · exact bridge011 period base pick
  · exact bridge012 period base pick
  · exact bridge013 period base pick
  · exact bridge014 period base pick
  · exact bridge015 period base pick
  · exact bridge016 period base pick
  · exact bridge017 period base pick
  · exact bridge018 period base pick
  · exact bridge019 period base pick
  · exact bridge020 period base pick
  · exact bridge021 period base pick
  · exact bridge022 period base pick
  · exact bridge023 period base pick
  · exact bridge024 period base pick
  · exact bridge025 period base pick
  · exact bridge026 period base pick
  · exact bridge027 period base pick
  · exact bridge028 period base pick
  · exact bridge029 period base pick
  · exact bridge030 period base pick
  · exact bridge031 period base pick
  · exact bridge032 period base pick
  · exact bridge033 period base pick
  · exact bridge034 period base pick
  · exact bridge035 period base pick
  · exact bridge036 period base pick
  · exact bridge037 period base pick
  · exact bridge038 period base pick
  · exact bridge039 period base pick
  · exact bridge040 period base pick
  · exact bridge041 period base pick
  · exact bridge042 period base pick
  · exact bridge043 period base pick
  · exact bridge044 period base pick
  · exact bridge045 period base pick
  · exact bridge046 period base pick
  · exact bridge047 period base pick
  · exact bridge048 period base pick
  · exact bridge049 period base pick
  · exact bridge050 period base pick
  · exact bridge051 period base pick
  · exact bridge052 period base pick
  · exact bridge053 period base pick
  · exact bridge054 period base pick
  · exact bridge055 period base pick
  · exact bridge056 period base pick
  · exact bridge057 period base pick
  · exact bridge058 period base pick
  · exact bridge059 period base pick
  · exact bridge060 period base pick
  · exact bridge061 period base pick
  · exact bridge062 period base pick
  · exact bridge063 period base pick
  · exact bridge064 period base pick
  · exact bridge065 period base pick
  · exact bridge066 period base pick
  · exact bridge067 period base pick
  · exact bridge068 period base pick
  · exact bridge069 period base pick
  · exact bridge070 period base pick
  · exact bridge071 period base pick
  · exact bridge072 period base pick
  · exact bridge073 period base pick
  · exact bridge074 period base pick
  · exact bridge075 period base pick
  · exact bridge076 period base pick
  · exact bridge077 period base pick
  · exact bridge078 period base pick
  · exact bridge079 period base pick
  · exact bridge080 period base pick
  · exact bridge081 period base pick
  · exact bridge082 period base pick
  · exact bridge083 period base pick
  · exact bridge084 period base pick
  · exact bridge085 period base pick
  · exact bridge086 period base pick
  · exact bridge087 period base pick
  · exact bridge088 period base pick
  · exact bridge089 period base pick
  · exact bridge090 period base pick
  · exact bridge091 period base pick
  · exact bridge092 period base pick
  · exact bridge093 period base pick
  · exact bridge094 period base pick
  · exact bridge095 period base pick
  · exact bridge096 period base pick
  · exact bridge097 period base pick
  · exact bridge098 period base pick
  · exact bridge099 period base pick
  · exact bridge100 period base pick
  · exact bridge101 period base pick
  · exact bridge102 period base pick
  · exact bridge103 period base pick
  · exact bridge104 period base pick
  · exact bridge105 period base pick
  · exact bridge106 period base pick
  · exact bridge107 period base pick
  · exact bridge108 period base pick
  · exact bridge109 period base pick
  · exact bridge110 period base pick
  · exact bridge111 period base pick
  · exact bridge112 period base pick
  · exact bridge113 period base pick
  · exact bridge114 period base pick
  · exact bridge115 period base pick
  · exact bridge116 period base pick
  · exact bridge117 period base pick
  · exact bridge118 period base pick
  · exact bridge119 period base pick
  · exact bridge120 period base pick
  · exact bridge121 period base pick
  · exact bridge122 period base pick
  · exact bridge123 period base pick
  · exact bridge124 period base pick
  · exact bridge125 period base pick
  · exact bridge126 period base pick
  · exact bridge127 period base pick
  · exact bridge128 period base pick
  · exact bridge129 period base pick
  · exact bridge130 period base pick
  · exact bridge131 period base pick
  · exact bridge132 period base pick
  · exact bridge133 period base pick
  · exact bridge134 period base pick
  · exact bridge135 period base pick
  · exact bridge136 period base pick
  · exact bridge137 period base pick
  · exact bridge138 period base pick
  · exact bridge139 period base pick
  · exact bridge140 period base pick
  · exact bridge141 period base pick
  · exact bridge142 period base pick
  · exact bridge143 period base pick
  · exact bridge144 period base pick
  · exact bridge145 period base pick
  · exact bridge146 period base pick
  · exact bridge147 period base pick
  · exact bridge148 period base pick
  · exact bridge149 period base pick
  · exact bridge150 period base pick
  · exact bridge151 period base pick
  · exact bridge152 period base pick
  · exact bridge153 period base pick
  · exact bridge154 period base pick
  · exact bridge155 period base pick
  · exact bridge156 period base pick
  · exact bridge157 period base pick
  · exact bridge158 period base pick
  · exact bridge159 period base pick
end CollatzLib.CycleShape.FiveRuns
