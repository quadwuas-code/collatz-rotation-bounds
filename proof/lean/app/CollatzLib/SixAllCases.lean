import CollatzLib.SixAllSet00
import CollatzLib.SixAllSet01
import CollatzLib.SixAllSet02
import CollatzLib.SixAllSet03
import CollatzLib.SixAllSet04
import CollatzLib.SixAllSet05
import CollatzLib.SixAllSet06
import CollatzLib.SixAllSet07
import CollatzLib.SixAllSet08
import CollatzLib.SixAllSet09
import CollatzLib.SixAllSet10
import CollatzLib.SixAllSet11
import CollatzLib.SixAllSet12
import CollatzLib.SixAllSet13
import CollatzLib.SixAllSet14
import CollatzLib.SixAllSet15
import CollatzLib.SixAllSet16
import CollatzLib.SixAllSet17
import CollatzLib.SixAllSet18
import CollatzLib.SixAllSet19
import CollatzLib.SixAllSet20
import CollatzLib.SixAllSet21
import CollatzLib.SixAllSet22
import CollatzLib.SixAllSet23
namespace CollatzLib.CycleShape.FiveRuns.SixPrice
open Radix
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
private theorem six_entries (ls:List Nat)(size:ls.length=6):∃a b c d e f,ls=[a,b,c,d,e,f]:=by
  cases ls with
  | nil=>simp at size
  | cons a tail=>
    cases tail with
    | nil=>simp at size
    | cons b tail=>
      cases tail with
      | nil=>simp at size
      | cons c tail=>
        cases tail with
        | nil=>simp at size
        | cons d tail=>
          cases tail with
          | nil=>simp at size
          | cons e tail=>
            cases tail with
            | nil=>simp at size
            | cons f tail=>
              cases tail with
              | nil=>exact ⟨_,_,_,_,_,_,rfl⟩
              | cons g t=>simp at size
theorem no_six_escape {s:List Nat}{tau:Nat}(d:Data)(b:d.Core s tau)
    (len:s.length=6)(bits:∀i∈s,i≤1)(ts:tau < 6):¬d.NoSave s:=by
  intro ns;obtain ⟨a,b0,c,d0,e,f,rfl⟩:=six_entries s len
  have a1:a=0 ∨ a=1:=by have q:=bits a (by simp);omega
  have b01:b0=0 ∨ b0=1:=by have q:=bits b0 (by simp);omega
  have c1:c=0 ∨ c=1:=by have q:=bits c (by simp);omega
  have d01:d0=0 ∨ d0=1:=by have q:=bits d0 (by simp);omega
  have e1:e=0 ∨ e=1:=by have q:=bits e (by simp);omega
  have f1:f=0 ∨ f=1:=by have q:=bits f (by simp);omega
  rcases a1 with rfl|rfl <;> rcases b01 with rfl|rfl <;> rcases c1 with rfl|rfl <;> rcases d01 with rfl|rfl <;> rcases e1 with rfl|rfl <;> rcases f1 with rfl|rfl <;> interval_cases tau
  · exact rc000 d b ns
  · exact rc001 d b ns
  · exact rc002 d b ns
  · exact rc003 d b ns
  · exact rc004 d b ns
  · exact rc005 d b ns
  · exact rc006 d b ns
  · exact rc007 d b ns
  · exact rc008 d b ns
  · exact rc009 d b ns
  · exact rc010 d b ns
  · exact rc011 d b ns
  · exact rc012 d b ns
  · exact rc013 d b ns
  · exact rc014 d b ns
  · exact rc015 d b ns
  · exact rc016 d b ns
  · exact rc017 d b ns
  · exact rc018 d b ns
  · exact rc019 d b ns
  · exact rc020 d b ns
  · exact rc021 d b ns
  · exact rc022 d b ns
  · exact rc023 d b ns
  · exact rc024 d b ns
  · exact rc025 d b ns
  · exact rc026 d b ns
  · exact rc027 d b ns
  · exact rc028 d b ns
  · exact rc029 d b ns
  · exact rc030 d b ns
  · exact rc031 d b ns
  · exact rc032 d b ns
  · exact rc033 d b ns
  · exact rc034 d b ns
  · exact rc035 d b ns
  · exact rc036 d b ns
  · exact rc037 d b ns
  · exact rc038 d b ns
  · exact rc039 d b ns
  · exact rc040 d b ns
  · exact rc041 d b ns
  · exact rc042 d b ns
  · exact rc043 d b ns
  · exact rc044 d b ns
  · exact rc045 d b ns
  · exact rc046 d b ns
  · exact rc047 d b ns
  · exact rc048 d b ns
  · exact rc049 d b ns
  · exact rc050 d b ns
  · exact rc051 d b ns
  · exact rc052 d b ns
  · exact rc053 d b ns
  · exact rc054 d b ns
  · exact rc055 d b ns
  · exact rc056 d b ns
  · exact rc057 d b ns
  · exact rc058 d b ns
  · exact rc059 d b ns
  · exact rc060 d b ns
  · exact rc061 d b ns
  · exact rc062 d b ns
  · exact rc063 d b ns
  · exact rc064 d b ns
  · exact rc065 d b ns
  · exact rc066 d b ns
  · exact rc067 d b ns
  · exact rc068 d b ns
  · exact rc069 d b ns
  · exact rc070 d b ns
  · exact rc071 d b ns
  · exact rc072 d b ns
  · exact rc073 d b ns
  · exact rc074 d b ns
  · exact rc075 d b ns
  · exact rc076 d b ns
  · exact rc077 d b ns
  · exact rc078 d b ns
  · exact rc079 d b ns
  · exact rc080 d b ns
  · exact rc081 d b ns
  · exact rc082 d b ns
  · exact rc083 d b ns
  · exact rc084 d b ns
  · exact rc085 d b ns
  · exact rc086 d b ns
  · exact rc087 d b ns
  · exact rc088 d b ns
  · exact rc089 d b ns
  · exact rc090 d b ns
  · exact rc091 d b ns
  · exact rc092 d b ns
  · exact rc093 d b ns
  · exact rc094 d b ns
  · exact rc095 d b ns
  · exact rc096 d b ns
  · exact rc097 d b ns
  · exact rc098 d b ns
  · exact rc099 d b ns
  · exact rc100 d b ns
  · exact rc101 d b ns
  · exact rc102 d b ns
  · exact rc103 d b ns
  · exact rc104 d b ns
  · exact rc105 d b ns
  · exact rc106 d b ns
  · exact rc107 d b ns
  · exact rc108 d b ns
  · exact rc109 d b ns
  · exact rc110 d b ns
  · exact rc111 d b ns
  · exact rc112 d b ns
  · exact rc113 d b ns
  · exact rc114 d b ns
  · exact rc115 d b ns
  · exact rc116 d b ns
  · exact rc117 d b ns
  · exact rc118 d b ns
  · exact rc119 d b ns
  · exact rc120 d b ns
  · exact rc121 d b ns
  · exact rc122 d b ns
  · exact rc123 d b ns
  · exact rc124 d b ns
  · exact rc125 d b ns
  · exact rc126 d b ns
  · exact rc127 d b ns
  · exact rc128 d b ns
  · exact rc129 d b ns
  · exact rc130 d b ns
  · exact rc131 d b ns
  · exact rc132 d b ns
  · exact rc133 d b ns
  · exact rc134 d b ns
  · exact rc135 d b ns
  · exact rc136 d b ns
  · exact rc137 d b ns
  · exact rc138 d b ns
  · exact rc139 d b ns
  · exact rc140 d b ns
  · exact rc141 d b ns
  · exact rc142 d b ns
  · exact rc143 d b ns
  · exact rc144 d b ns
  · exact rc145 d b ns
  · exact rc146 d b ns
  · exact rc147 d b ns
  · exact rc148 d b ns
  · exact rc149 d b ns
  · exact rc150 d b ns
  · exact rc151 d b ns
  · exact rc152 d b ns
  · exact rc153 d b ns
  · exact rc154 d b ns
  · exact rc155 d b ns
  · exact rc156 d b ns
  · exact rc157 d b ns
  · exact rc158 d b ns
  · exact rc159 d b ns
  · exact rc160 d b ns
  · exact rc161 d b ns
  · exact rc162 d b ns
  · exact rc163 d b ns
  · exact rc164 d b ns
  · exact rc165 d b ns
  · exact rc166 d b ns
  · exact rc167 d b ns
  · exact rc168 d b ns
  · exact rc169 d b ns
  · exact rc170 d b ns
  · exact rc171 d b ns
  · exact rc172 d b ns
  · exact rc173 d b ns
  · exact rc174 d b ns
  · exact rc175 d b ns
  · exact rc176 d b ns
  · exact rc177 d b ns
  · exact rc178 d b ns
  · exact rc179 d b ns
  · exact rc180 d b ns
  · exact rc181 d b ns
  · exact rc182 d b ns
  · exact rc183 d b ns
  · exact rc184 d b ns
  · exact rc185 d b ns
  · exact rc186 d b ns
  · exact rc187 d b ns
  · exact rc188 d b ns
  · exact rc189 d b ns
  · exact rc190 d b ns
  · exact rc191 d b ns
  · exact rc192 d b ns
  · exact rc193 d b ns
  · exact rc194 d b ns
  · exact rc195 d b ns
  · exact rc196 d b ns
  · exact rc197 d b ns
  · exact rc198 d b ns
  · exact rc199 d b ns
  · exact rc200 d b ns
  · exact rc201 d b ns
  · exact rc202 d b ns
  · exact rc203 d b ns
  · exact rc204 d b ns
  · exact rc205 d b ns
  · exact rc206 d b ns
  · exact rc207 d b ns
  · exact rc208 d b ns
  · exact rc209 d b ns
  · exact rc210 d b ns
  · exact rc211 d b ns
  · exact rc212 d b ns
  · exact rc213 d b ns
  · exact rc214 d b ns
  · exact rc215 d b ns
  · exact rc216 d b ns
  · exact rc217 d b ns
  · exact rc218 d b ns
  · exact rc219 d b ns
  · exact rc220 d b ns
  · exact rc221 d b ns
  · exact rc222 d b ns
  · exact rc223 d b ns
  · exact rc224 d b ns
  · exact rc225 d b ns
  · exact rc226 d b ns
  · exact rc227 d b ns
  · exact rc228 d b ns
  · exact rc229 d b ns
  · exact rc230 d b ns
  · exact rc231 d b ns
  · exact rc232 d b ns
  · exact rc233 d b ns
  · exact rc234 d b ns
  · exact rc235 d b ns
  · exact rc236 d b ns
  · exact rc237 d b ns
  · exact rc238 d b ns
  · exact rc239 d b ns
  · exact rc240 d b ns
  · exact rc241 d b ns
  · exact rc242 d b ns
  · exact rc243 d b ns
  · exact rc244 d b ns
  · exact rc245 d b ns
  · exact rc246 d b ns
  · exact rc247 d b ns
  · exact rc248 d b ns
  · exact rc249 d b ns
  · exact rc250 d b ns
  · exact rc251 d b ns
  · exact rc252 d b ns
  · exact rc253 d b ns
  · exact rc254 d b ns
  · exact rc255 d b ns
  · exact rc256 d b ns
  · exact rc257 d b ns
  · exact rc258 d b ns
  · exact rc259 d b ns
  · exact rc260 d b ns
  · exact rc261 d b ns
  · exact rc262 d b ns
  · exact rc263 d b ns
  · exact rc264 d b ns
  · exact rc265 d b ns
  · exact rc266 d b ns
  · exact rc267 d b ns
  · exact rc268 d b ns
  · exact rc269 d b ns
  · exact rc270 d b ns
  · exact rc271 d b ns
  · exact rc272 d b ns
  · exact rc273 d b ns
  · exact rc274 d b ns
  · exact rc275 d b ns
  · exact rc276 d b ns
  · exact rc277 d b ns
  · exact rc278 d b ns
  · exact rc279 d b ns
  · exact rc280 d b ns
  · exact rc281 d b ns
  · exact rc282 d b ns
  · exact rc283 d b ns
  · exact rc284 d b ns
  · exact rc285 d b ns
  · exact rc286 d b ns
  · exact rc287 d b ns
  · exact rc288 d b ns
  · exact rc289 d b ns
  · exact rc290 d b ns
  · exact rc291 d b ns
  · exact rc292 d b ns
  · exact rc293 d b ns
  · exact rc294 d b ns
  · exact rc295 d b ns
  · exact rc296 d b ns
  · exact rc297 d b ns
  · exact rc298 d b ns
  · exact rc299 d b ns
  · exact rc300 d b ns
  · exact rc301 d b ns
  · exact rc302 d b ns
  · exact rc303 d b ns
  · exact rc304 d b ns
  · exact rc305 d b ns
  · exact rc306 d b ns
  · exact rc307 d b ns
  · exact rc308 d b ns
  · exact rc309 d b ns
  · exact rc310 d b ns
  · exact rc311 d b ns
  · exact rc312 d b ns
  · exact rc313 d b ns
  · exact rc314 d b ns
  · exact rc315 d b ns
  · exact rc316 d b ns
  · exact rc317 d b ns
  · exact rc318 d b ns
  · exact rc319 d b ns
  · exact rc320 d b ns
  · exact rc321 d b ns
  · exact rc322 d b ns
  · exact rc323 d b ns
  · exact rc324 d b ns
  · exact rc325 d b ns
  · exact rc326 d b ns
  · exact rc327 d b ns
  · exact rc328 d b ns
  · exact rc329 d b ns
  · exact rc330 d b ns
  · exact rc331 d b ns
  · exact rc332 d b ns
  · exact rc333 d b ns
  · exact rc334 d b ns
  · exact rc335 d b ns
  · exact rc336 d b ns
  · exact rc337 d b ns
  · exact rc338 d b ns
  · exact rc339 d b ns
  · exact rc340 d b ns
  · exact rc341 d b ns
  · exact rc342 d b ns
  · exact rc343 d b ns
  · exact rc344 d b ns
  · exact rc345 d b ns
  · exact rc346 d b ns
  · exact rc347 d b ns
  · exact rc348 d b ns
  · exact rc349 d b ns
  · exact rc350 d b ns
  · exact rc351 d b ns
  · exact rc352 d b ns
  · exact rc353 d b ns
  · exact rc354 d b ns
  · exact rc355 d b ns
  · exact rc356 d b ns
  · exact rc357 d b ns
  · exact rc358 d b ns
  · exact rc359 d b ns
  · exact rc360 d b ns
  · exact rc361 d b ns
  · exact rc362 d b ns
  · exact rc363 d b ns
  · exact rc364 d b ns
  · exact rc365 d b ns
  · exact rc366 d b ns
  · exact rc367 d b ns
  · exact rc368 d b ns
  · exact rc369 d b ns
  · exact rc370 d b ns
  · exact rc371 d b ns
  · exact rc372 d b ns
  · exact rc373 d b ns
  · exact rc374 d b ns
  · exact rc375 d b ns
  · exact rc376 d b ns
  · exact rc377 d b ns
  · exact rc378 d b ns
  · exact rc379 d b ns
  · exact rc380 d b ns
  · exact rc381 d b ns
  · exact rc382 d b ns
  · exact rc383 d b ns
end CollatzLib.CycleShape.FiveRuns.SixPrice
