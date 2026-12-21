import CollatzLib.CheckedGrid
namespace CollatzLib.CycleShape
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
/-- Finite verified census interpolation, NOT enumeration of possible cycles. Each row is a uniform arithmetic gate. -/
private theorem b12_l2_k224_0 : OddCensus 4096 0 ∧ GridScore 10000000 4096 0 := by
  have z : OddCensus 4096 0:=OddCensus.base (fun n hp h=>basin4096 hp h)
  exact ⟨z,GridScore.base (by decide) z⟩
private theorem b12_l2_k224_1 : OddCensus 6144 704 ∧ GridScore 10000000 6144 572917 :=
  check_grid_node (m:=6) (d:=4) (Q:=48) (c:=15) (depth:=4) b12_l2_k224_0.1 b12_l2_k224_0.2 (by decide)
private theorem b12_l2_k224_2 : OddCensus 8192 1023 ∧ GridScore 10000000 8192 989177 :=
  check_grid_node (m:=8) (d:=5) (Q:=16) (c:=56) (depth:=4) b12_l2_k224_0.1 b12_l2_k224_1.2 (by decide)
private theorem b12_l2_k224_3 : OddCensus 12288 2048 ∧ GridScore 10000000 12288 1822511 :=
  check_grid_node (m:=7) (d:=4) (Q:=48) (c:=35) (depth:=4) b12_l2_k224_0.1 b12_l2_k224_2.2 (by decide)
private theorem b12_l2_k224_4 : OddCensus 16384 2816 ∧ GridScore 10000000 16384 2395428 :=
  check_grid_node (m:=9) (d:=5) (Q:=16) (c:=126) (depth:=4) b12_l2_k224_0.1 b12_l2_k224_3.2 (by decide)
private theorem b12_l2_k224_5 : OddCensus 24576 4195 ∧ GridScore 10000000 24576 3248903 :=
  check_grid_node (m:=12) (d:=7) (Q:=3) (c:=792) (depth:=4) b12_l2_k224_2.1 b12_l2_k224_4.2 (by decide)
private theorem b12_l2_k224_6 : OddCensus 32768 6294 ∧ GridScore 10000000 32768 3889162 :=
  check_grid_node (m:=10) (d:=6) (Q:=16) (c:=210) (depth:=4) b12_l2_k224_3.1 b12_l2_k224_5.2 (by decide)
private theorem b12_l2_k224_7 : OddCensus 49152 8955 ∧ GridScore 10000000 49152 4800112 :=
  check_grid_node (m:=13) (d:=8) (Q:=3) (c:=1287) (depth:=4) b12_l2_k224_5.1 b12_l2_k224_6.2 (by decide)
private theorem b12_l2_k224_8 : OddCensus 65536 12687 ∧ GridScore 10000000 65536 5445407 :=
  check_grid_node (m:=10) (d:=6) (Q:=32) (c:=210) (depth:=4) b12_l2_k224_5.1 b12_l2_k224_7.2 (by decide)
private theorem b12_l2_k224_9 : OddCensus 98304 17149 ∧ GridScore 10000000 98304 6317651 :=
  check_grid_node (m:=14) (d:=8) (Q:=3) (c:=3003) (depth:=4) b12_l2_k224_5.1 b12_l2_k224_8.2 (by decide)
private theorem b12_l2_k224_10 : OddCensus 131072 25553 ∧ GridScore 10000000 131072 6967498 :=
  check_grid_node (m:=10) (d:=6) (Q:=64) (c:=210) (depth:=4) b12_l2_k224_7.1 b12_l2_k224_9.2 (by decide)
private theorem b12_l2_k224_11 : OddCensus 196608 32587 ∧ GridScore 10000000 196608 7796229 :=
  check_grid_node (m:=15) (d:=9) (Q:=3) (c:=5005) (depth:=4) b12_l2_k224_8.1 b12_l2_k224_10.2 (by decide)
private theorem b12_l2_k224_12 : OddCensus 262144 46999 ∧ GridScore 10000000 262144 8393853 :=
  check_grid_node (m:=15) (d:=9) (Q:=4) (c:=5005) (depth:=4) b12_l2_k224_9.1 b12_l2_k224_11.2 (by decide)
private theorem b12_l2_k224_13 : OddCensus 393216 62375 ∧ GridScore 10000000 393216 9186993 :=
  check_grid_node (m:=16) (d:=10) (Q:=3) (c:=8008) (depth:=4) b12_l2_k224_11.1 b12_l2_k224_12.2 (by decide)
private theorem b12_l2_k224_14 : OddCensus 524288 91681 ∧ GridScore 10000000 524288 9769886 :=
  check_grid_node (m:=16) (d:=10) (Q:=4) (c:=8008) (depth:=4) b12_l2_k224_12.1 b12_l2_k224_13.2 (by decide)
private theorem b12_l2_k224_15 : OddCensus 786432 115071 ∧ GridScore 10000000 786432 10501488 :=
  check_grid_node (m:=17) (d:=10) (Q:=3) (c:=19448) (depth:=4) b12_l2_k224_11.1 b12_l2_k224_14.2 (by decide)
private theorem b12_l2_k224_16 : OddCensus 1048576 170725 ∧ GridScore 10000000 1048576 11044209 :=
  check_grid_node (m:=17) (d:=10) (Q:=4) (c:=19448) (depth:=4) b12_l2_k224_12.1 b12_l2_k224_15.2 (by decide)
private theorem b12_l2_k224_17 : OddCensus 1572864 227343 ∧ GridScore 10000000 1572864 11766913 :=
  check_grid_node (m:=17) (d:=10) (Q:=6) (c:=19448) (depth:=4) b12_l2_k224_13.1 b12_l2_k224_16.2 (by decide)
private theorem b12_l2_k224_18 : OddCensus 2097152 304131 ∧ GridScore 10000000 2097152 12250317 :=
  check_grid_node (m:=18) (d:=11) (Q:=4) (c:=31824) (depth:=4) b12_l2_k224_15.1 b12_l2_k224_17.2 (by decide)
private theorem b12_l2_k224_19 : OddCensus 3145728 445007 ∧ GridScore 10000000 3145728 12957637 :=
  check_grid_node (m:=17) (d:=10) (Q:=12) (c:=19448) (depth:=4) b12_l2_k224_15.1 b12_l2_k224_18.2 (by decide)
private theorem b12_l2_k224_20 : OddCensus 4194304 605463 ∧ GridScore 10000000 4194304 13438816 :=
  check_grid_node (m:=18) (d:=11) (Q:=8) (c:=31824) (depth:=4) b12_l2_k224_17.1 b12_l2_k224_19.2 (by decide)
private theorem b12_l2_k224_21 : OddCensus 6291456 832309 ∧ GridScore 10000000 6291456 14100276 :=
  check_grid_node (m:=20) (d:=12) (Q:=3) (c:=125970) (depth:=4) b12_l2_k224_18.1 b12_l2_k224_20.2 (by decide)
private theorem b12_l2_k224_22 : OddCensus 8388608 1138227 ∧ GridScore 10000000 8388608 14552567 :=
  check_grid_node (m:=18) (d:=11) (Q:=16) (c:=31824) (depth:=4) b12_l2_k224_19.1 b12_l2_k224_21.2 (by decide)
private theorem b12_l2_k224_23 : OddCensus 12582912 1636465 ∧ GridScore 10000000 12582912 15202840 :=
  check_grid_node (m:=21) (d:=13) (Q:=3) (c:=203490) (depth:=4) b12_l2_k224_21.1 b12_l2_k224_22.2 (by decide)
private theorem b12_l2_k224_24 : OddCensus 16777216 2218749 ∧ GridScore 10000000 16777216 15643666 :=
  check_grid_node (m:=18) (d:=11) (Q:=32) (c:=31824) (depth:=4) b12_l2_k224_21.1 b12_l2_k224_23.2 (by decide)
private theorem b12_l2_k224_25 : OddCensus 25165824 3029927 ∧ GridScore 10000000 25165824 16245659 :=
  check_grid_node (m:=22) (d:=13) (Q:=3) (c:=497420) (depth:=4) b12_l2_k224_21.1 b12_l2_k224_24.2 (by decide)
private theorem b12_l2_k224_26 : OddCensus 33554432 4346325 ∧ GridScore 10000000 33554432 16677428 :=
  check_grid_node (m:=18) (d:=11) (Q:=64) (c:=31824) (depth:=4) b12_l2_k224_23.1 b12_l2_k224_25.2 (by decide)
private theorem b12_l2_k224_27 : OddCensus 50331648 5617297 ∧ GridScore 10000000 50331648 17235457 :=
  check_grid_node (m:=23) (d:=14) (Q:=3) (c:=817190) (depth:=4) b12_l2_k224_24.1 b12_l2_k224_26.2 (by decide)
private theorem b12_l2_k224_28 : OddCensus 67108864 8127749 ∧ GridScore 10000000 67108864 17639167 :=
  check_grid_node (m:=23) (d:=14) (Q:=4) (c:=817190) (depth:=4) b12_l2_k224_25.1 b12_l2_k224_27.2 (by decide)
private theorem b12_l2_k224_29 : OddCensus 100663296 10777991 ∧ GridScore 10000000 100663296 18174516 :=
  check_grid_node (m:=24) (d:=15) (Q:=3) (c:=1307504) (depth:=4) b12_l2_k224_27.1 b12_l2_k224_28.2 (by decide)
private theorem b12_l2_k224_30 : OddCensus 134217728 15812941 ∧ GridScore 10000000 134217728 18567235 :=
  check_grid_node (m:=23) (d:=14) (Q:=8) (c:=817190) (depth:=4) b12_l2_k224_27.1 b12_l2_k224_29.2 (by decide)
private theorem b12_l2_k224_31 : OddCensus 201326592 19871317 ∧ GridScore 10000000 201326592 19060745 :=
  check_grid_node (m:=25) (d:=15) (Q:=3) (c:=3268760) (depth:=4) b12_l2_k224_27.1 b12_l2_k224_30.2 (by decide)
private theorem b12_l2_k224_32 : OddCensus 268435456 29470005 ∧ GridScore 10000000 268435456 19426693 :=
  check_grid_node (m:=23) (d:=14) (Q:=16) (c:=817190) (depth:=4) b12_l2_k224_29.1 b12_l2_k224_31.2 (by decide)
private theorem b12_l2_k224_33 : OddCensus 402653184 37770305 ∧ GridScore 10000000 402653184 19895711 :=
  check_grid_node (m:=26) (d:=16) (Q:=3) (c:=5311735) (depth:=4) b12_l2_k224_30.1 b12_l2_k224_32.2 (by decide)
private theorem b12_l2_k224_34 : OddCensus 536870912 52807363 ∧ GridScore 10000000 536870912 20223583 :=
  check_grid_node (m:=26) (d:=16) (Q:=4) (c:=5311735) (depth:=4) b12_l2_k224_31.1 b12_l2_k224_33.2 (by decide)
private theorem b12_l2_k224_35 : OddCensus 805306368 71046761 ∧ GridScore 10000000 805306368 20664700 :=
  check_grid_node (m:=27) (d:=17) (Q:=3) (c:=8436285) (depth:=4) b12_l2_k224_33.1 b12_l2_k224_34.2 (by decide)
private theorem b12_l2_k224_36 : OddCensus 1073741824 102722047 ∧ GridScore 10000000 1073741824 20983592 :=
  check_grid_node (m:=27) (d:=17) (Q:=4) (c:=8436285) (depth:=4) b12_l2_k224_34.1 b12_l2_k224_35.2 (by decide)
private theorem b12_l2_k224_37 : OddCensus 1610612736 130468079 ∧ GridScore 10000000 1610612736 21388619 :=
  check_grid_node (m:=28) (d:=17) (Q:=3) (c:=21474180) (depth:=4) b12_l2_k224_33.1 b12_l2_k224_36.2 (by decide)
private theorem b12_l2_k224_38 : OddCensus 2147483648 191812263 ∧ GridScore 10000000 2147483648 21686351 :=
  check_grid_node (m:=26) (d:=16) (Q:=16) (c:=5311735) (depth:=4) b12_l2_k224_35.1 b12_l2_k224_37.2 (by decide)
private theorem b12_l2_k224_39 : OddCensus 3221225472 256442309 ∧ GridScore 10000000 3221225472 22084402 :=
  check_grid_node (m:=28) (d:=17) (Q:=6) (c:=21474180) (depth:=4) b12_l2_k224_35.1 b12_l2_k224_38.2 (by decide)
private theorem b12_l2_k224_40 : OddCensus 4294967296 344002292 ∧ GridScore 10000000 4294967296 22351383 :=
  check_grid_node (m:=29) (d:=18) (Q:=4) (c:=34597290) (depth:=4) b12_l2_k224_37.1 b12_l2_k224_39.2 (by decide)
private theorem b12_l2_k224_41 : OddCensus 6442450944 501259175 ∧ GridScore 10000000 6442450944 22740412 :=
  check_grid_node (m:=28) (d:=17) (Q:=12) (c:=21474180) (depth:=4) b12_l2_k224_37.1 b12_l2_k224_40.2 (by decide)
private theorem b12_l2_k224_42 : OddCensus 8589934592 683510735 ∧ GridScore 10000000 8589934592 23005650 :=
  check_grid_node (m:=29) (d:=18) (Q:=8) (c:=34597290) (depth:=4) b12_l2_k224_39.1 b12_l2_k224_41.2 (by decide)
private theorem b12_l2_k224_43 : OddCensus 12884901888 948278626 ∧ GridScore 10000000 12884901888 23373631 :=
  check_grid_node (m:=31) (d:=19) (Q:=3) (c:=141120525) (depth:=4) b12_l2_k224_40.1 b12_l2_k224_42.2 (by decide)
private theorem b12_l2_k224_44 : OddCensus 17179869184 1284217956 ∧ GridScore 10000000 17179869184 23622803 :=
  check_grid_node (m:=29) (d:=18) (Q:=16) (c:=34597290) (depth:=4) b12_l2_k224_41.1 b12_l2_k224_43.2 (by decide)
private theorem b12_l2_k224_45 : OddCensus 25769803776 1873971522 ∧ GridScore 10000000 25769803776 23986402 :=
  check_grid_node (m:=32) (d:=20) (Q:=3) (c:=225792840) (depth:=4) b12_l2_k224_43.1 b12_l2_k224_44.2 (by decide)
private theorem b12_l2_k224_46 : OddCensus 34359738368 2514196188 ∧ GridScore 10000000 34359738368 24230312 :=
  check_grid_node (m:=29) (d:=18) (Q:=32) (c:=34597290) (depth:=4) b12_l2_k224_43.1 b12_l2_k224_45.2 (by decide)
private theorem b12_l2_k224_47 : OddCensus 51539607552 3496963852 ∧ GridScore 10000000 51539607552 24569563 :=
  check_grid_node (m:=33) (d:=20) (Q:=3) (c:=573166440) (depth:=4) b12_l2_k224_43.1 b12_l2_k224_46.2 (by decide)
private theorem b12_l2_k224_48 : OddCensus 68719476736 4934628575 ∧ GridScore 10000000 68719476736 24808924 :=
  check_grid_node (m:=29) (d:=18) (Q:=64) (c:=34597290) (depth:=4) b12_l2_k224_45.1 b12_l2_k224_47.2 (by decide)
private theorem b12_l2_k224_49 : OddCensus 103079215104 6461762724 ∧ GridScore 10000000 103079215104 25122361 :=
  check_grid_node (m:=34) (d:=21) (Q:=3) (c:=927983760) (depth:=4) b12_l2_k224_46.1 b12_l2_k224_48.2 (by decide)
private theorem b12_l2_k224_50 : OddCensus 137438953472 9418313656 ∧ GridScore 10000000 137438953472 25350786 :=
  check_grid_node (m:=34) (d:=21) (Q:=4) (c:=927983760) (depth:=4) b12_l2_k224_47.1 b12_l2_k224_49.2 (by decide)
private theorem b12_l2_k224_51 : OddCensus 206158430208 12496774896 ∧ GridScore 10000000 206158430208 25653873 :=
  check_grid_node (m:=35) (d:=22) (Q:=3) (c:=1476337800) (depth:=4) b12_l2_k224_49.1 b12_l2_k224_50.2 (by decide)
private theorem b12_l2_k224_52 : OddCensus 274877906944 18304462332 ∧ GridScore 10000000 274877906944 25875844 :=
  check_grid_node (m:=34) (d:=21) (Q:=8) (c:=927983760) (depth:=4) b12_l2_k224_49.1 b12_l2_k224_51.2 (by decide)
private theorem b12_l2_k224_53 : OddCensus 412316860416 23188319388 ∧ GridScore 10000000 412316860416 26157040 :=
  check_grid_node (m:=36) (d:=22) (Q:=3) (c:=3796297200) (depth:=4) b12_l2_k224_49.1 b12_l2_k224_52.2 (by decide)
private theorem b12_l2_k224_54 : OddCensus 549755813888 34208390844 ∧ GridScore 10000000 549755813888 26364456 :=
  check_grid_node (m:=34) (d:=21) (Q:=16) (c:=927983760) (depth:=4) b12_l2_k224_51.1 b12_l2_k224_53.2 (by decide)
private theorem b12_l2_k224_55 : OddCensus 824633720832 45949888224 ∧ GridScore 10000000 824633720832 26643064 :=
  check_grid_node (m:=36) (d:=22) (Q:=6) (c:=3796297200) (depth:=4) b12_l2_k224_51.1 b12_l2_k224_54.2 (by decide)
private theorem b12_l2_k224_56 : OddCensus 1099511627776 61944947766 ∧ GridScore 10000000 1099511627776 26830860 :=
  check_grid_node (m:=37) (d:=23) (Q:=4) (c:=6107086800) (depth:=4) b12_l2_k224_53.1 b12_l2_k224_55.2 (by decide)
private theorem b12_l2_k224_57 : OddCensus 1649267441664 90094546044 ∧ GridScore 10000000 1649267441664 27103996 :=
  check_grid_node (m:=36) (d:=22) (Q:=12) (c:=3796297200) (depth:=4) b12_l2_k224_53.1 b12_l2_k224_56.2 (by decide)
private theorem b12_l2_k224_58 : OddCensus 2199023255552 123463144980 ∧ GridScore 10000000 2199023255552 27291145 :=
  check_grid_node (m:=37) (d:=23) (Q:=8) (c:=6107086800) (depth:=4) b12_l2_k224_55.1 b12_l2_k224_57.2 (by decide)
private theorem b12_l2_k224_59 : OddCensus 3298534883328 171862708668 ∧ GridScore 10000000 3298534883328 27551659 :=
  check_grid_node (m:=39) (d:=24) (Q:=3) (c:=25140840660) (depth:=4) b12_l2_k224_56.1 b12_l2_k224_58.2 (by decide)
private theorem b12_l2_k224_60 : OddCensus 4398046511104 232202183430 ∧ GridScore 10000000 4398046511104 27727648 :=
  check_grid_node (m:=37) (d:=23) (Q:=16) (c:=6107086800) (depth:=4) b12_l2_k224_57.1 b12_l2_k224_59.2 (by decide)
private theorem b12_l2_k224_61 : OddCensus 6597069766656 341267836780 ∧ GridScore 10000000 6597069766656 27986300 :=
  check_grid_node (m:=40) (d:=25) (Q:=3) (c:=40225345056) (depth:=4) b12_l2_k224_59.1 b12_l2_k224_60.2 (by decide)
private theorem b12_l2_k224_62 : OddCensus 8796093022208 456077983440 ∧ GridScore 10000000 8796093022208 28159134 :=
  check_grid_node (m:=37) (d:=23) (Q:=32) (c:=6107086800) (depth:=4) b12_l2_k224_59.1 b12_l2_k224_61.2 (by decide)
private theorem b12_l2_k224_63 : OddCensus 13194139533312 636931459764 ∧ GridScore 10000000 13194139533312 28400504 :=
  check_grid_node (m:=41) (d:=25) (Q:=3) (c:=103077446706) (depth:=4) b12_l2_k224_59.1 b12_l2_k224_62.2 (by decide)
private theorem b12_l2_k224_64 : OddCensus 17592186044416 896779510198 ∧ GridScore 10000000 17592186044416 28570425 :=
  check_grid_node (m:=37) (d:=23) (Q:=64) (c:=6107086800) (depth:=4) b12_l2_k224_61.1 b12_l2_k224_63.2 (by decide)
private theorem b12_l2_k224_65 : OddCensus 26388279066624 1179284584020 ∧ GridScore 10000000 26388279066624 28793874 :=
  check_grid_node (m:=42) (d:=26) (Q:=3) (c:=166509721602) (depth:=4) b12_l2_k224_62.1 b12_l2_k224_64.2 (by decide)
private theorem b12_l2_k224_66 : OddCensus 35184372088832 1721741360634 ∧ GridScore 10000000 35184372088832 28956991 :=
  check_grid_node (m:=42) (d:=26) (Q:=4) (c:=166509721602) (depth:=4) b12_l2_k224_63.1 b12_l2_k224_65.2 (by decide)
private theorem b12_l2_k224_67 : OddCensus 52776558133248 2291709583348 ∧ GridScore 10000000 52776558133248 29174106 :=
  check_grid_node (m:=43) (d:=27) (Q:=3) (c:=265182149218) (depth:=4) b12_l2_k224_65.1 b12_l2_k224_66.2 (by decide)
private theorem b12_l2_k224_68 : OddCensus 70368744177664 3348904385760 ∧ GridScore 10000000 70368744177664 29332742 :=
  check_grid_node (m:=42) (d:=26) (Q:=8) (c:=166509721602) (depth:=4) b12_l2_k224_65.1 b12_l2_k224_67.2 (by decide)
private theorem b12_l2_k224_69 : OddCensus 105553116266496 4250029995160 ∧ GridScore 10000000 105553116266496 29534064 :=
  check_grid_node (m:=44) (d:=27) (Q:=3) (c:=686353797976) (depth:=4) b12_l2_k224_65.1 b12_l2_k224_68.2 (by decide)
private theorem b12_l2_k224_70 : OddCensus 140737488355328 6269345886538 ∧ GridScore 10000000 140737488355328 29682552 :=
  check_grid_node (m:=42) (d:=26) (Q:=16) (c:=166509721602) (depth:=4) b12_l2_k224_67.1 b12_l2_k224_69.2 (by decide)
private theorem b12_l2_k224_71 : OddCensus 211106232532992 8112692450416 ∧ GridScore 10000000 211106232532992 29874700 :=
  check_grid_node (m:=45) (d:=28) (Q:=3) (c:=1103068603890) (depth:=4) b12_l2_k224_68.1 b12_l2_k224_70.2 (by decide)
private theorem b12_l2_k224_72 : OddCensus 281474976710656 11395712092144 ∧ GridScore 10000000 281474976710656 30009653 :=
  check_grid_node (m:=45) (d:=28) (Q:=4) (c:=1103068603890) (depth:=4) b12_l2_k224_69.1 b12_l2_k224_71.2 (by decide)
private theorem b12_l2_k224_73 : OddCensus 422212465065984 15427831557662 ∧ GridScore 10000000 422212465065984 30192356 :=
  check_grid_node (m:=46) (d:=29) (Q:=3) (c:=1749695026860) (depth:=4) b12_l2_k224_71.1 b12_l2_k224_72.2 (by decide)
private theorem b12_l2_k224_74 : OddCensus 562949953421312 22368420753013 ∧ GridScore 10000000 562949953421312 30324804 :=
  check_grid_node (m:=46) (d:=29) (Q:=4) (c:=1749695026860) (depth:=4) b12_l2_k224_72.1 b12_l2_k224_73.2 (by decide)
private theorem b12_l2_k224_75 : OddCensus 844424930131968 28403653114220 ∧ GridScore 10000000 844424930131968 30492988 :=
  check_grid_node (m:=47) (d:=29) (Q:=3) (c:=4568648125690) (depth:=4) b12_l2_k224_71.1 b12_l2_k224_74.2 (by decide)
private theorem b12_l2_k224_76 : OddCensus 1125899906842624 41628665913270 ∧ GridScore 10000000 1125899906842624 30616234 :=
  check_grid_node (m:=45) (d:=28) (Q:=16) (c:=1103068603890) (depth:=4) b12_l2_k224_73.1 b12_l2_k224_75.2 (by decide)
private theorem b12_l2_k224_77 : OddCensus 1688849860263936 56009752885270 ∧ GridScore 10000000 1688849860263936 30782057 :=
  check_grid_node (m:=47) (d:=29) (Q:=6) (c:=4568648125690) (depth:=4) b12_l2_k224_73.1 b12_l2_k224_76.2 (by decide)
private theorem b12_l2_k224_78 : OddCensus 2251799813685248 75522358666241 ∧ GridScore 10000000 2251799813685248 30893853 :=
  check_grid_node (m:=48) (d:=30) (Q:=4) (c:=7309837001104) (depth:=4) b12_l2_k224_75.1 b12_l2_k224_77.2 (by decide)
private theorem b12_l2_k224_79 : OddCensus 3377699720527872 109567495769436 ∧ GridScore 10000000 3377699720527872 31056046 :=
  check_grid_node (m:=47) (d:=29) (Q:=12) (c:=4568648125690) (depth:=4) b12_l2_k224_75.1 b12_l2_k224_78.2 (by decide)
private theorem b12_l2_k224_80 : OddCensus 4503599627370496 150247163989312 ∧ GridScore 10000000 4503599627370496 31167252 :=
  check_grid_node (m:=48) (d:=30) (Q:=8) (c:=7309837001104) (depth:=4) b12_l2_k224_77.1 b12_l2_k224_79.2 (by decide)
private theorem b12_l2_k224_81 : OddCensus 6755399441055744 209700571345481 ∧ GridScore 10000000 6755399441055744 31322462 :=
  check_grid_node (m:=50) (d:=31) (Q:=3) (c:=30405943383200) (depth:=4) b12_l2_k224_78.1 b12_l2_k224_80.2 (by decide)
private theorem b12_l2_k224_82 : OddCensus 9007199254740992 282336082793513 ∧ GridScore 10000000 9007199254740992 31426948 :=
  check_grid_node (m:=48) (d:=30) (Q:=16) (c:=7309837001104) (depth:=4) b12_l2_k224_79.1 b12_l2_k224_81.2 (by decide)
private theorem b12_l2_k224_83 : OddCensus 13510798882111488 417038053104351 ∧ GridScore 10000000 13510798882111488 31581284 :=
  check_grid_node (m:=51) (d:=32) (Q:=3) (c:=48459472266975) (depth:=4) b12_l2_k224_81.1 b12_l2_k224_82.2 (by decide)
private theorem b12_l2_k224_84 : OddCensus 18014398509481984 555237745393635 ∧ GridScore 10000000 18014398509481984 31684024 :=
  check_grid_node (m:=48) (d:=30) (Q:=32) (c:=7309837001104) (depth:=4) b12_l2_k224_81.1 b12_l2_k224_83.2 (by decide)
private theorem b12_l2_k224_85 : OddCensus 27021597764222976 780163643139333 ∧ GridScore 10000000 27021597764222976 31828384 :=
  check_grid_node (m:=52) (d:=32) (Q:=3) (c:=125994627894135) (depth:=4) b12_l2_k224_81.1 b12_l2_k224_84.2 (by decide)
private theorem b12_l2_k224_86 : OddCensus 36028797018963968 1092406166016652 ∧ GridScore 10000000 36028797018963968 31929452 :=
  check_grid_node (m:=48) (d:=30) (Q:=64) (c:=7309837001104) (depth:=4) b12_l2_k224_83.1 b12_l2_k224_85.2 (by decide)
private theorem b12_l2_k224_87 : OddCensus 54043195528445952 1443146437459153 ∧ GridScore 10000000 54043195528445952 32062970 :=
  check_grid_node (m:=53) (d:=33) (Q:=3) (c:=202355008436035) (depth:=4) b12_l2_k224_84.1 b12_l2_k224_86.2 (by decide)
private theorem b12_l2_k224_88 : OddCensus 72057594037927936 2112026681237610 ∧ GridScore 10000000 72057594037927936 32160671 :=
  check_grid_node (m:=53) (d:=33) (Q:=4) (c:=202355008436035) (depth:=4) b12_l2_k224_85.1 b12_l2_k224_87.2 (by decide)
private theorem b12_l2_k224_89 : OddCensus 108086391056891904 2812919738399743 ∧ GridScore 10000000 108086391056891904 32290795 :=
  check_grid_node (m:=54) (d:=34) (Q:=3) (c:=321387366339585) (depth:=4) b12_l2_k224_87.1 b12_l2_k224_88.2 (by decide)
private theorem b12_l2_k224_90 : OddCensus 144115188075855872 4106872513655707 ∧ GridScore 10000000 144115188075855872 32385786 :=
  check_grid_node (m:=53) (d:=33) (Q:=8) (c:=202355008436035) (depth:=4) b12_l2_k224_87.1 b12_l2_k224_89.2 (by decide)
private theorem b12_l2_k224_91 : OddCensus 216172782113783808 5227961792837937 ∧ GridScore 10000000 216172782113783808 32506707 :=
  check_grid_node (m:=55) (d:=34) (Q:=3) (c:=841728816603675) (depth:=4) b12_l2_k224_87.1 b12_l2_k224_90.2 (by decide)
private theorem b12_l2_k224_92 : OddCensus 288230376151711744 7696417544760092 ∧ GridScore 10000000 288230376151711744 32595715 :=
  check_grid_node (m:=53) (d:=33) (Q:=16) (c:=202355008436035) (depth:=4) b12_l2_k224_89.1 b12_l2_k224_91.2 (by decide)
private theorem b12_l2_k224_93 : OddCensus 432345564227567616 10382550449157311 ∧ GridScore 10000000 432345564227567616 32715788 :=
  check_grid_node (m:=55) (d:=34) (Q:=6) (c:=841728816603675) (depth:=4) b12_l2_k224_89.1 b12_l2_k224_92.2 (by decide)
private theorem b12_l2_k224_94 : OddCensus 576460752303423488 14047344187382967 ∧ GridScore 10000000 576460752303423488 32797016 :=
  check_grid_node (m:=56) (d:=35) (Q:=4) (c:=1346766106565880) (depth:=4) b12_l2_k224_91.1 b12_l2_k224_93.2 (by decide)
private theorem b12_l2_k224_95 : OddCensus 864691128455135232 20367223214353073 ∧ GridScore 10000000 864691128455135232 32914788 :=
  check_grid_node (m:=55) (d:=34) (Q:=12) (c:=841728816603675) (depth:=4) b12_l2_k224_91.1 b12_l2_k224_94.2 (by decide)
private theorem b12_l2_k224_96 : OddCensus 1152921504606846976 28021315238247371 ∧ GridScore 10000000 1152921504606846976 32995804 :=
  check_grid_node (m:=56) (d:=35) (Q:=8) (c:=1346766106565880) (depth:=4) b12_l2_k224_93.1 b12_l2_k224_95.2 (by decide)
private theorem b12_l2_k224_97 : OddCensus 1729382256910270464 39169473083558397 ∧ GridScore 10000000 1729382256910270464 33109052 :=
  check_grid_node (m:=58) (d:=36) (Q:=3) (c:=5621728217559090) (depth:=4) b12_l2_k224_94.1 b12_l2_k224_96.2 (by decide)
private theorem b12_l2_k224_98 : OddCensus 2305843009213693952 52704958661018183 ∧ GridScore 10000000 2305843009213693952 33185243 :=
  check_grid_node (m:=56) (d:=35) (Q:=16) (c:=1346766106565880) (depth:=4) b12_l2_k224_95.1 b12_l2_k224_97.2 (by decide)
private theorem b12_l2_k224_99 : OddCensus 3458764513820540928 78128044830181159 ∧ GridScore 10000000 3458764513820540928 33298186 :=
  check_grid_node (m:=59) (d:=37) (Q:=3) (c:=8964377427999630) (depth:=4) b12_l2_k224_97.1 b12_l2_k224_98.2 (by decide)
private theorem b12_l2_k224_100 : OddCensus 4611686018427387904 103844943976888617 ∧ GridScore 10000000 4611686018427387904 33373246 :=
  check_grid_node (m:=56) (d:=35) (Q:=32) (c:=1346766106565880) (depth:=4) b12_l2_k224_97.1 b12_l2_k224_99.2 (by decide)
private theorem b12_l2_k224_101 : OddCensus 6917529027641081856 146069291931241587 ∧ GridScore 10000000 6917529027641081856 33478826 :=
  check_grid_node (m:=60) (d:=37) (Q:=3) (c:=23385332420868600) (depth:=4) b12_l2_k224_97.1 b12_l2_k224_100.2 (by decide)
private theorem b12_l2_k224_102 : OddCensus 9223372036854775808 204539192485326589 ∧ GridScore 10000000 9223372036854775808 33552747 :=
  check_grid_node (m:=56) (d:=35) (Q:=64) (c:=1346766106565880) (depth:=4) b12_l2_k224_99.1 b12_l2_k224_101.2 (by decide)
private theorem b12_l2_k224_103 : OddCensus 13835058055282163712 270669471890263433 ∧ GridScore 10000000 13835058055282163712 33650568 :=
  check_grid_node (m:=61) (d:=38) (Q:=3) (c:=37539612570341700) (depth:=4) b12_l2_k224_100.1 b12_l2_k224_102.2 (by decide)
private theorem b12_l2_k224_104 : OddCensus 18446744073709551616 396306083801303811 ∧ GridScore 10000000 18446744073709551616 33722181 :=
  check_grid_node (m:=61) (d:=38) (Q:=4) (c:=37539612570341700) (depth:=4) b12_l2_k224_101.1 b12_l2_k224_103.2 (by decide)
private theorem b12_l2_k224_105 : OddCensus 27670116110564327424 528968103985815509 ∧ GridScore 10000000 27670116110564327424 33817766 :=
  check_grid_node (m:=62) (d:=39) (Q:=3) (c:=59678358445158600) (depth:=4) b12_l2_k224_103.1 b12_l2_k224_104.2 (by decide)
private theorem b12_l2_k224_106 : OddCensus 36893488147419103232 771143055630387881 ∧ GridScore 10000000 36893488147419103232 33887439 :=
  check_grid_node (m:=61) (d:=38) (Q:=8) (c:=37539612570341700) (depth:=4) b12_l2_k224_103.1 b12_l2_k224_105.2 (by decide)
private theorem b12_l2_k224_107 : OddCensus 55340232221128654848 982120638459837877 ∧ GridScore 10000000 55340232221128654848 33976174 :=
  check_grid_node (m:=63) (d:=39) (Q:=3) (c:=156655690918541325) (depth:=4) b12_l2_k224_103.1 b12_l2_k224_106.2 (by decide)
private theorem b12_l2_k224_108 : OddCensus 73786976294838206464 1446503007509376997 ∧ GridScore 10000000 73786976294838206464 34041520 :=
  check_grid_node (m:=61) (d:=38) (Q:=16) (c:=37539612570341700) (depth:=4) b12_l2_k224_105.1 b12_l2_k224_107.2 (by decide)
private theorem b12_l2_k224_109 : OddCensus 110680464442257309696 1879426025213610713 ∧ GridScore 10000000 110680464442257309696 34126424 :=
  check_grid_node (m:=64) (d:=40) (Q:=3) (c:=250649105469666120) (depth:=4) b12_l2_k224_106.1 b12_l2_k224_108.2 (by decide)
private theorem b12_l2_k224_110 : OddCensus 147573952589676412928 2644545092834672125 ∧ GridScore 10000000 147573952589676412928 34186158 :=
  check_grid_node (m:=64) (d:=40) (Q:=4) (c:=250649105469666120) (depth:=4) b12_l2_k224_107.1 b12_l2_k224_109.2 (by decide)
private theorem b12_l2_k224_111 : OddCensus 221360928884514619392 3592949777815599593 ∧ GridScore 10000000 221360928884514619392 34267314 :=
  check_grid_node (m:=65) (d:=41) (Q:=3) (c:=397370533061665800) (depth:=4) b12_l2_k224_109.1 b12_l2_k224_110.2 (by decide)
private theorem b12_l2_k224_112 : OddCensus 295147905179352825856 5204274933963279209 ∧ GridScore 10000000 295147905179352825856 34326090 :=
  check_grid_node (m:=64) (d:=40) (Q:=8) (c:=250649105469666120) (depth:=4) b12_l2_k224_109.1 b12_l2_k224_111.2 (by decide)
private theorem b12_l2_k224_113 : OddCensus 442721857769029238784 6615603998422763291 ∧ GridScore 10000000 442721857769029238784 34400806 :=
  check_grid_node (m:=66) (d:=41) (Q:=3) (c:=1049058207282797712) (depth:=4) b12_l2_k224_109.1 b12_l2_k224_112.2 (by decide)
private theorem b12_l2_k224_114 : OddCensus 590295810358705651712 9688506110523325169 ∧ GridScore 10000000 590295810358705651712 34455516 :=
  check_grid_node (m:=64) (d:=40) (Q:=16) (c:=250649105469666120) (depth:=4) b12_l2_k224_111.1 b12_l2_k224_113.2 (by decide)
private theorem b12_l2_k224_115 : OddCensus 885443715538058477568 13065305724233904749 ∧ GridScore 10000000 885443715538058477568 34529295 :=
  check_grid_node (m:=66) (d:=41) (Q:=6) (c:=1049058207282797712) (depth:=4) b12_l2_k224_111.1 b12_l2_k224_114.2 (by decide)
private theorem b12_l2_k224_116 : OddCensus 1180591620717411303424 17664389611069815827 ∧ GridScore 10000000 1180591620717411303424 34579170 :=
  check_grid_node (m:=67) (d:=42) (Q:=4) (c:=1673497616379701112) (depth:=4) b12_l2_k224_113.1 b12_l2_k224_115.2 (by decide)
private theorem b12_l2_k224_117 : OddCensus 1770887431076116955136 25560315891259373603 ∧ GridScore 10000000 1770887431076116955136 34651339 :=
  check_grid_node (m:=66) (d:=41) (Q:=12) (c:=1049058207282797712) (depth:=4) b12_l2_k224_113.1 b12_l2_k224_116.2 (by decide)
private theorem b12_l2_k224_118 : OddCensus 2361183241434822606848 35162876949528009821 ∧ GridScore 10000000 2361183241434822606848 34700980 :=
  check_grid_node (m:=67) (d:=42) (Q:=8) (c:=1673497616379701112) (depth:=4) b12_l2_k224_115.1 b12_l2_k224_117.2 (by decide)
private theorem b12_l2_k224_119 : OddCensus 3541774862152233910272 49201945154244790547 ∧ GridScore 10000000 3541774862152233910272 34770440 :=
  check_grid_node (m:=69) (d:=43) (Q:=3) (c:=7023301266595310928) (depth:=4) b12_l2_k224_116.1 b12_l2_k224_118.2 (by decide)
private theorem b12_l2_k224_120 : OddCensus 4722366482869645213696 66072529804298566235 ∧ GridScore 10000000 4722366482869645213696 34817079 :=
  check_grid_node (m:=67) (d:=42) (Q:=16) (c:=1673497616379701112) (depth:=4) b12_l2_k224_117.1 b12_l2_k224_119.2 (by decide)
private theorem b12_l2_k224_121 : OddCensus 7083549724304467820544 98176645909415580375 ∧ GridScore 10000000 7083549724304467820544 34886379 :=
  check_grid_node (m:=70) (d:=44) (Q:=3) (c:=11173433833219812840) (depth:=4) b12_l2_k224_119.1 b12_l2_k224_120.2 (by decide)
private theorem b12_l2_k224_122 : OddCensus 9444732965739290427392 130226372980323175811 ∧ GridScore 10000000 9444732965739290427392 34932340 :=
  check_grid_node (m:=67) (d:=42) (Q:=32) (c:=1673497616379701112) (depth:=4) b12_l2_k224_119.1 b12_l2_k224_121.2 (by decide)
private theorem b12_l2_k224_123 : OddCensus 14167099448608935641088 183742116782191731375 ∧ GridScore 10000000 14167099448608935641088 34997189 :=
  check_grid_node (m:=71) (d:=44) (Q:=3) (c:=29381992672540989320) (depth:=4) b12_l2_k224_119.1 b12_l2_k224_122.2 (by decide)
private theorem b12_l2_k224_124 : OddCensus 18889465931478580854784 256542573024023333391 ∧ GridScore 10000000 18889465931478580854784 35042460 :=
  check_grid_node (m:=67) (d:=42) (Q:=64) (c:=1673497616379701112) (depth:=4) b12_l2_k224_121.1 b12_l2_k224_123.2 (by decide)
private theorem b12_l2_k224_125 : OddCensus 28334198897217871282176 340287568123679230027 ∧ GridScore 10000000 28334198897217871282176 35102509 :=
  check_grid_node (m:=72) (d:=45) (Q:=3) (c:=47011188276065582912) (depth:=4) b12_l2_k224_122.1 b12_l2_k224_124.2 (by decide)
private theorem b12_l2_k224_126 : OddCensus 37778931862957161709568 498833909497225812699 ∧ GridScore 10000000 37778931862957161709568 35146523 :=
  check_grid_node (m:=72) (d:=45) (Q:=4) (c:=47011188276065582912) (depth:=4) b12_l2_k224_123.1 b12_l2_k224_125.2 (by decide)
private theorem b12_l2_k224_127 : OddCensus 56668397794435742564352 666041654049237886189 ∧ GridScore 10000000 56668397794435742564352 35205290 :=
  check_grid_node (m:=73) (d:=46) (Q:=3) (c:=74604711829408425056) (depth:=4) b12_l2_k224_125.1 b12_l2_k224_126.2 (by decide)
private theorem b12_l2_k224_128 : OddCensus 75557863725914323419136 970068348044561224579 ∧ GridScore 10000000 75557863725914323419136 35248086 :=
  check_grid_node (m:=67) (d:=42) (Q:=256) (c:=1673497616379701112) (depth:=4) b12_l2_k224_125.1 b12_l2_k224_127.2 (by decide)
private theorem b12_l2_k224_129 : OddCensus 113336795588871485128704 1238038492538961767403 ∧ GridScore 10000000 113336795588871485128704 35302704 :=
  check_grid_node (m:=74) (d:=46) (Q:=3) (c:=197169595549150837648) (depth:=4) b12_l2_k224_125.1 b12_l2_k224_128.2 (by decide)
private theorem b12_l2_k224_130 : OddCensus 151115727451828646838272 1821378227337696184377 ∧ GridScore 10000000 151115727451828646838272 35342881 :=
  check_grid_node (m:=72) (d:=45) (Q:=16) (c:=47011188276065582912) (depth:=4) b12_l2_k224_127.1 b12_l2_k224_129.2 (by decide)
private theorem b12_l2_k224_131 : OddCensus 226673591177742970257408 2461543502879802960941 ∧ GridScore 10000000 226673591177742970257408 35397179 :=
  check_grid_node (m:=74) (d:=46) (Q:=6) (c:=197169595549150837648) (depth:=4) b12_l2_k224_127.1 b12_l2_k224_130.2 (by decide)
private theorem b12_l2_k224_132 : OddCensus 302231454903657293676544 3337327364891738337471 ∧ GridScore 10000000 302231454903657293676544 35433987 :=
  check_grid_node (m:=75) (d:=47) (Q:=4) (c:=314632333323113038800) (depth:=4) b12_l2_k224_129.1 b12_l2_k224_131.2 (by decide)
private theorem b12_l2_k224_133 : OddCensus 453347182355485940514816 4829042190200091916907 ∧ GridScore 10000000 453347182355485940514816 35487247 :=
  check_grid_node (m:=74) (d:=46) (Q:=12) (c:=197169595549150837648) (depth:=4) b12_l2_k224_129.1 b12_l2_k224_132.2 (by decide)
private theorem b12_l2_k224_134 : OddCensus 604462909807314587353088 6660121247585356101077 ∧ GridScore 10000000 604462909807314587353088 35523975 :=
  check_grid_node (m:=75) (d:=47) (Q:=8) (c:=314632333323113038800) (depth:=4) b12_l2_k224_131.1 b12_l2_k224_133.2 (by decide)
private theorem b12_l2_k224_135 : OddCensus 906694364710971881029632 9328700276375054352745 ∧ GridScore 10000000 906694364710971881029632 35575419 :=
  check_grid_node (m:=77) (d:=48) (Q:=3) (c:=1322721562217570045300) (depth:=4) b12_l2_k224_132.1 b12_l2_k224_134.2 (by decide)
private theorem b12_l2_k224_136 : OddCensus 1208925819614629174706176 12526434722160272673823 ∧ GridScore 10000000 1208925819614629174706176 35609958 :=
  check_grid_node (m:=75) (d:=47) (Q:=16) (c:=314632333323113038800) (depth:=4) b12_l2_k224_133.1 b12_l2_k224_135.2 (by decide)
private theorem b12_l2_k224_137 : OddCensus 1813388729421943762059264 18642867070551988131625 ∧ GridScore 10000000 1813388729421943762059264 35661362 :=
  check_grid_node (m:=77) (d:=48) (Q:=6) (c:=1322721562217570045300) (depth:=4) b12_l2_k224_134.1 b12_l2_k224_136.2 (by decide)
private theorem b12_l2_k224_138 : OddCensus 2417851639229258349412352 24723485340295415866577 ∧ GridScore 10000000 2417851639229258349412352 35695447 :=
  check_grid_node (m:=75) (d:=47) (Q:=32) (c:=314632333323113038800) (depth:=4) b12_l2_k224_135.1 b12_l2_k224_137.2 (by decide)
private theorem b12_l2_k224_139 : OddCensus 3626777458843887524118528 34893656472166405929653 ∧ GridScore 10000000 3626777458843887524118528 35743553 :=
  check_grid_node (m:=79) (d:=49) (Q:=3) (c:=5544632834275283414380) (depth:=4) b12_l2_k224_135.1 b12_l2_k224_138.2 (by decide)
private theorem b12_l2_k224_140 : OddCensus 4835703278458516698824704 48732674240941785635933 ∧ GridScore 10000000 4835703278458516698824704 35777146 :=
  check_grid_node (m:=75) (d:=47) (Q:=64) (c:=314632333323113038800) (depth:=4) b12_l2_k224_137.1 b12_l2_k224_139.2 (by decide)
private theorem b12_l2_k224_141 : OddCensus 7253554917687775048237056 64714901139160846012593 ∧ GridScore 10000000 7253554917687775048237056 35821756 :=
  check_grid_node (m:=80) (d:=50) (Q:=3) (c:=8871412534840453463008) (depth:=4) b12_l2_k224_138.1 b12_l2_k224_140.2 (by decide)
private theorem b12_l2_k224_142 : OddCensus 9671406556917033397649408 94880780170464551148677 ∧ GridScore 10000000 9671406556917033397649408 35854458 :=
  check_grid_node (m:=80) (d:=50) (Q:=4) (c:=8871412534840453463008) (depth:=4) b12_l2_k224_139.1 b12_l2_k224_141.2 (by decide)
private theorem b12_l2_k224_143 : OddCensus 14507109835375550096474112 126887237524174381430691 ∧ GridScore 10000000 14507109835375550096474112 35898191 :=
  check_grid_node (m:=81) (d:=51) (Q:=3) (c:=14089890496511308441248) (depth:=4) b12_l2_k224_141.1 b12_l2_k224_142.2 (by decide)
private theorem b12_l2_k224_144 : OddCensus 19342813113834066795298816 184374366863269110506469 ∧ GridScore 10000000 19342813113834066795298816 35929965 :=
  check_grid_node (m:=75) (d:=47) (Q:=256) (c:=314632333323113038800) (depth:=4) b12_l2_k224_141.1 b12_l2_k224_143.2 (by decide)
private theorem b12_l2_k224_145 : OddCensus 29014219670751100192948224 235633279989022364007345 ∧ GridScore 10000000 29014219670751100192948224 35970572 :=
  check_grid_node (m:=82) (d:=51) (Q:=3) (c:=37270032926255719102656) (depth:=4) b12_l2_k224_141.1 b12_l2_k224_144.2 (by decide)
private theorem b12_l2_k224_146 : OddCensus 38685626227668133590597632 346840024417934247233779 ∧ GridScore 10000000 38685626227668133590597632 36000458 :=
  check_grid_node (m:=80) (d:=50) (Q:=16) (c:=8871412534840453463008) (depth:=4) b12_l2_k224_143.1 b12_l2_k224_145.2 (by decide)
private theorem b12_l2_k224_147 : OddCensus 58028439341502200385896448 468723995223897417420195 ∧ GridScore 10000000 58028439341502200385896448 36040846 :=
  check_grid_node (m:=82) (d:=51) (Q:=6) (c:=37270032926255719102656) (depth:=4) b12_l2_k224_143.1 b12_l2_k224_146.2 (by decide)
private theorem b12_l2_k224_148 : OddCensus 77371252455336267181195264 636103836653892788959536 ∧ GridScore 10000000 77371252455336267181195264 36068251 :=
  check_grid_node (m:=83) (d:=52) (Q:=4) (c:=59488706401523551644624) (depth:=4) b12_l2_k224_145.1 b12_l2_k224_147.2 (by decide)
private theorem b12_l2_k224_149 : OddCensus 116056878683004400771792896 919306795388468435986353 ∧ GridScore 10000000 116056878683004400771792896 36107857 :=
  check_grid_node (m:=82) (d:=51) (Q:=12) (c:=37270032926255719102656) (depth:=4) b12_l2_k224_145.1 b12_l2_k224_148.2 (by decide)
private theorem b12_l2_k224_150 : OddCensus 154742504910672534362390528 1269665108553638267324577 ∧ GridScore 10000000 154742504910672534362390528 36135208 :=
  check_grid_node (m:=83) (d:=52) (Q:=8) (c:=59488706401523551644624) (depth:=4) b12_l2_k224_147.1 b12_l2_k224_149.2 (by decide)
private theorem b12_l2_k224_151 : OddCensus 232113757366008801543585792 1778886891110434074573620 ∧ GridScore 10000000 232113757366008801543585792 36173528 :=
  check_grid_node (m:=85) (d:=53) (Q:=3) (c:=250441841808300801145410) (depth:=4) b12_l2_k224_148.1 b12_l2_k224_150.2 (by decide)
private theorem b12_l2_k224_152 : OddCensus 309485009821345068724781056 2387698836492993327477720 ∧ GridScore 10000000 309485009821345068724781056 36199245 :=
  check_grid_node (m:=83) (d:=52) (Q:=16) (c:=59488706401523551644624) (depth:=4) b12_l2_k224_149.1 b12_l2_k224_151.2 (by decide)
private theorem b12_l2_k224_153 : OddCensus 464227514732017603087171584 3555231217466720838552745 ∧ GridScore 10000000 464227514732017603087171584 36237537 :=
  check_grid_node (m:=85) (d:=53) (Q:=6) (c:=250441841808300801145410) (depth:=4) b12_l2_k224_150.1 b12_l2_k224_152.2 (by decide)
private theorem b12_l2_k224_154 : OddCensus 618970019642690137449562112 4715670973319483857556354 ∧ GridScore 10000000 618970019642690137449562112 36262933 :=
  check_grid_node (m:=83) (d:=52) (Q:=32) (c:=59488706401523551644624) (depth:=4) b12_l2_k224_151.1 b12_l2_k224_153.2 (by decide)
private theorem b12_l2_k224_155 : OddCensus 928455029464035206174343168 6655838685972190713033164 ∧ GridScore 10000000 928455029464035206174343168 36298777 :=
  check_grid_node (m:=87) (d:=54) (Q:=3) (c:=1051518440185020535448910) (depth:=4) b12_l2_k224_151.1 b12_l2_k224_154.2 (by decide)
private theorem b12_l2_k224_156 : OddCensus 1237940039285380274899124224 9295309196329863596200816 ∧ GridScore 10000000 1237940039285380274899124224 36323806 :=
  check_grid_node (m:=83) (d:=52) (Q:=64) (c:=59488706401523551644624) (depth:=4) b12_l2_k224_153.1 b12_l2_k224_155.2 (by decide)
private theorem b12_l2_k224_157 : OddCensus 1856910058928070412348686336 12357103899292170356212310 ∧ GridScore 10000000 1856910058928070412348686336 36357080 :=
  check_grid_node (m:=88) (d:=55) (Q:=3) (c:=1682429504296032856718256) (depth:=4) b12_l2_k224_154.1 b12_l2_k224_156.2 (by decide)
private theorem b12_l2_k224_158 : OddCensus 2475880078570760549798248448 18117988074931220461017098 ∧ GridScore 10000000 2475880078570760549798248448 36381473 :=
  check_grid_node (m:=88) (d:=55) (Q:=4) (c:=1682429504296032856718256) (depth:=4) b12_l2_k224_155.1 b12_l2_k224_157.2 (by decide)
private theorem b12_l2_k224_159 : OddCensus 3713820117856140824697372672 24261991887631572515782822 ∧ GridScore 10000000 3713820117856140824697372672 36414138 :=
  check_grid_node (m:=89) (d:=56) (Q:=3) (c:=2673861176470480790141514) (depth:=4) b12_l2_k224_157.1 b12_l2_k224_158.2 (by decide)
private theorem b12_l2_k224_160 : OddCensus 4951760157141521099596496896 35183925629189784578487197 ∧ GridScore 10000000 4951760157141521099596496896 36437823 :=
  check_grid_node (m:=83) (d:=52) (Q:=256) (c:=59488706401523551644624) (depth:=4) b12_l2_k224_157.1 b12_l2_k224_159.2 (by decide)
private theorem b12_l2_k224_161 : OddCensus 7427640235712281649394745344 45015606851142040889098358 ∧ GridScore 10000000 7427640235712281649394745344 36468126 :=
  check_grid_node (m:=90) (d:=56) (Q:=3) (c:=7077867820068919738609890) (depth:=4) b12_l2_k224_157.1 b12_l2_k224_160.2 (by decide)
private theorem b12_l2_k224_162 : OddCensus 9903520314283042199192993792 66289872980481348258390580 ∧ GridScore 10000000 9903520314283042199192993792 36490438 :=
  check_grid_node (m:=88) (d:=55) (Q:=16) (c:=1682429504296032856718256) (depth:=4) b12_l2_k224_159.1 b12_l2_k224_161.2 (by decide)
private theorem b12_l2_k224_163 : OddCensus 14855280471424563298789490688 86284459079544290481309143 ∧ GridScore 10000000 14855280471424563298789490688 36519480 :=
  check_grid_node (m:=91) (d:=57) (Q:=3) (c:=11299753888180205196728070) (depth:=4) b12_l2_k224_160.1 b12_l2_k224_162.2 (by decide)
private theorem b12_l2_k224_164 : OddCensus 19807040628566084398385987584 121666407026673799743331277 ∧ GridScore 10000000 19807040628566084398385987584 36539956 :=
  check_grid_node (m:=91) (d:=57) (Q:=4) (c:=11299753888180205196728070) (depth:=4) b12_l2_k224_161.1 b12_l2_k224_163.2 (by decide)
private theorem b12_l2_k224_165 : OddCensus 29710560942849126597578981376 165801354767300764573993955 ∧ GridScore 10000000 29710560942849126597578981376 36567859 :=
  check_grid_node (m:=92) (d:=58) (Q:=3) (c:=17923747546768601346534180) (depth:=4) b12_l2_k224_163.1 b12_l2_k224_164.2 (by decide)
private theorem b12_l2_k224_166 : OddCensus 39614081257132168796771975168 239586059430607808189774981 ∧ GridScore 10000000 39614081257132168796771975168 36588020 :=
  check_grid_node (m:=91) (d:=57) (Q:=8) (c:=11299753888180205196728070) (depth:=4) b12_l2_k224_163.1 b12_l2_k224_165.2 (by decide)
private theorem b12_l2_k224_167 : OddCensus 59421121885698253195157962752 304985127549211626391365449 ∧ GridScore 10000000 59421121885698253195157962752 36613684 :=
  check_grid_node (m:=93) (d:=58) (Q:=3) (c:=47625957767127997863647964) (depth:=4) b12_l2_k224_163.1 b12_l2_k224_166.2 (by decide)
private theorem b12_l2_k224_168 : OddCensus 79228162514264337593543950336 446854288744250547039514658 ∧ GridScore 10000000 79228162514264337593543950336 36632485 :=
  check_grid_node (m:=91) (d:=57) (Q:=16) (c:=11299753888180205196728070) (depth:=4) b12_l2_k224_165.1 b12_l2_k224_167.2 (by decide)
private theorem b12_l2_k224_169 : OddCensus 118842243771396506390315925504 603202691706635436394106567 ∧ GridScore 10000000 118842243771396506390315925504 36657864 :=
  check_grid_node (m:=93) (d:=58) (Q:=6) (c:=47625957767127997863647964) (depth:=4) b12_l2_k224_165.1 b12_l2_k224_168.2 (by decide)
private theorem b12_l2_k224_170 : OddCensus 158456325028528675187087900672 817621856670569023842420077 ∧ GridScore 10000000 158456325028528675187087900672 36675064 :=
  check_grid_node (m:=94) (d:=59) (Q:=4) (c:=75878644578136132189540824) (depth:=4) b12_l2_k224_167.1 b12_l2_k224_169.2 (by decide)
private theorem b12_l2_k224_171 : OddCensus 237684487542793012780631851008 1179787801427880970031590673 ∧ GridScore 10000000 237684487542793012780631851008 36699883 :=
  check_grid_node (m:=93) (d:=58) (Q:=12) (c:=47625957767127997863647964) (depth:=4) b12_l2_k224_167.1 b12_l2_k224_170.2 (by decide)
private theorem b12_l2_k224_172 : OddCensus 316912650057057350374175801344 1628476149949350231296215823 ∧ GridScore 10000000 316912650057057350374175801344 36717012 :=
  check_grid_node (m:=94) (d:=59) (Q:=8) (c:=75878644578136132189540824) (depth:=4) b12_l2_k224_169.1 b12_l2_k224_171.2 (by decide)
private theorem b12_l2_k224_173 : OddCensus 475368975085586025561263702016 2282209215485908488305805419 ∧ GridScore 10000000 475368975085586025561263702016 36741017 :=
  check_grid_node (m:=96) (d:=60) (Q:=3) (c:=320376499329908113689172368) (depth:=4) b12_l2_k224_170.1 b12_l2_k224_172.2 (by decide)
private theorem b12_l2_k224_174 : OddCensus 633825300114114700748351602688 3059455808206191427352124309 ∧ GridScore 10000000 633825300114114700748351602688 36757107 :=
  check_grid_node (m:=94) (d:=59) (Q:=16) (c:=75878644578136132189540824) (depth:=4) b12_l2_k224_171.1 b12_l2_k224_173.2 (by decide)
private theorem b12_l2_k224_175 : OddCensus 950737950171172051122527404032 4557650867580029160222986507 ∧ GridScore 10000000 950737950171172051122527404032 36781077 :=
  check_grid_node (m:=96) (d:=60) (Q:=6) (c:=320376499329908113689172368) (depth:=4) b12_l2_k224_172.1 b12_l2_k224_174.2 (by decide)
private theorem b12_l2_k224_176 : OddCensus 1267650600228229401496703205376 6041545229042529402946872691 ∧ GridScore 10000000 1267650600228229401496703205376 36796964 :=
  check_grid_node (m:=94) (d:=59) (Q:=32) (c:=75878644578136132189540824) (depth:=4) b12_l2_k224_173.1 b12_l2_k224_175.2 (by decide)
private theorem b12_l2_k224_177 : OddCensus 1901475900342344102245054808064 8541550880752895366624299169 ∧ GridScore 10000000 1901475900342344102245054808064 36819425 :=
  check_grid_node (m:=98) (d:=61) (Q:=3) (c:=1349357112374881049503443744) (depth:=4) b12_l2_k224_173.1 b12_l2_k224_176.2 (by decide)
private theorem b12_l2_k224_178 : OddCensus 2535301200456458802993406410752 11905443984986151857021436175 ∧ GridScore 10000000 2535301200456458802993406410752 36835078 :=
  check_grid_node (m:=94) (d:=59) (Q:=64) (c:=75878644578136132189540824) (depth:=4) b12_l2_k224_175.1 b12_l2_k224_177.2 (by decide)
private theorem b12_l2_k224_179 : OddCensus 3802951800684688204490109616128 15849899986232323272387233073 ∧ GridScore 10000000 3802951800684688204490109616128 36855917 :=
  check_grid_node (m:=99) (d:=62) (Q:=3) (c:=2154618614921181030658724688) (depth:=4) b12_l2_k224_176.1 b12_l2_k224_178.2 (by decide)
private theorem b12_l2_k224_180 : OddCensus 5070602400912917605986812821504 23237137115565140760221198505 ∧ GridScore 10000000 5070602400912917605986812821504 36871193 :=
  check_grid_node (m:=94) (d:=59) (Q:=128) (c:=75878644578136132189540824) (depth:=4) b12_l2_k224_177.1 b12_l2_k224_179.2 (by decide)
private theorem b12_l2_k224_181 : OddCensus 7605903601369376408980219232256 31141027984901071891943621403 ∧ GridScore 10000000 7605903601369376408980219232256 36891665 :=
  check_grid_node (m:=100) (d:=63) (Q:=3) (c:=3420029547493938143902737600) (depth:=4) b12_l2_k224_179.1 b12_l2_k224_180.2 (by decide)
private theorem b12_l2_k224_182 : OddCensus 10141204801825835211973625643008 45070193546149694927097346869 ∧ GridScore 10000000 10141204801825835211973625643008 36906480 :=
  check_grid_node (m:=94) (d:=59) (Q:=256) (c:=75878644578136132189540824) (depth:=4) b12_l2_k224_179.1 b12_l2_k224_181.2 (by decide)
private theorem b12_l2_k224_183 : OddCensus 15211807202738752817960438464512 57822277377224533231578159753 ∧ GridScore 10000000 15211807202738752817960438464512 36925486 :=
  check_grid_node (m:=101) (d:=63) (Q:=3) (c:=9090078534128625066688855200) (depth:=4) b12_l2_k224_179.1 b12_l2_k224_182.2 (by decide)
private theorem b12_l2_k224_184 : OddCensus 20282409603651670423947251286016 85086979149444938173865603504 ∧ GridScore 10000000 20282409603651670423947251286016 36939470 :=
  check_grid_node (m:=99) (d:=62) (Q:=16) (c:=2154618614921181030658724688) (depth:=4) b12_l2_k224_181.1 b12_l2_k224_183.2 (by decide)
private theorem b12_l2_k224_185 : OddCensus 30423614405477505635920876929024 115085782766885491810325474763 ∧ GridScore 10000000 30423614405477505635920876929024 36958384 :=
  check_grid_node (m:=101) (d:=63) (Q:=6) (c:=9090078534128625066688855200) (depth:=4) b12_l2_k224_181.1 b12_l2_k224_184.2 (by decide)
private theorem b12_l2_k224_186 : OddCensus 40564819207303340847894502572032 156356621251948275441446065848 ∧ GridScore 10000000 40564819207303340847894502572032 36971233 :=
  check_grid_node (m:=102) (d:=64) (Q:=4) (c:=14487312663767496200035362975) (depth:=4) b12_l2_k224_183.1 b12_l2_k224_185.2 (by decide)
private theorem b12_l2_k224_187 : OddCensus 60847228810955011271841753858048 225711786941193373068341866473 ∧ GridScore 10000000 60847228810955011271841753858048 36989781 :=
  check_grid_node (m:=101) (d:=63) (Q:=12) (c:=9090078534128625066688855200) (depth:=4) b12_l2_k224_183.1 b12_l2_k224_186.2 (by decide)
private theorem b12_l2_k224_188 : OddCensus 81129638414606681695789005144064 312154470516332976230061286953 ∧ GridScore 10000000 81129638414606681695789005144064 37002607 :=
  check_grid_node (m:=102) (d:=64) (Q:=8) (c:=14487312663767496200035362975) (depth:=4) b12_l2_k224_185.1 b12_l2_k224_187.2 (by decide)
private theorem b12_l2_k224_189 : OddCensus 121694457621910022543683507716096 437800358321642550943664381028 ∧ GridScore 10000000 121694457621910022543683507716096 37020595 :=
  check_grid_node (m:=104) (d:=65) (Q:=3) (c:=61218182743304701891431482520) (depth:=4) b12_l2_k224_186.1 b12_l2_k224_188.2 (by decide)
private theorem b12_l2_k224_190 : OddCensus 162259276829213363391578010288128 587004381148513761171190855488 ∧ GridScore 10000000 162259276829213363391578010288128 37032654 :=
  check_grid_node (m:=102) (d:=64) (Q:=16) (c:=14487312663767496200035362975) (depth:=4) b12_l2_k224_187.1 b12_l2_k224_189.2 (by decide)
private theorem b12_l2_k224_191 : OddCensus 243388915243820045087367015432192 875041944655721527234497917313 ∧ GridScore 10000000 243388915243820045087367015432192 37050631 :=
  check_grid_node (m:=104) (d:=65) (Q:=6) (c:=61218182743304701891431482520) (depth:=4) b12_l2_k224_188.1 b12_l2_k224_190.2 (by decide)
private theorem b12_l2_k224_192 : OddCensus 324518553658426726783156020576256 1160385546736283327149362359058 ∧ GridScore 10000000 324518553658426726783156020576256 37062551 :=
  check_grid_node (m:=102) (d:=64) (Q:=32) (c:=14487312663767496200035362975) (depth:=4) b12_l2_k224_189.1 b12_l2_k224_191.2 (by decide)
private theorem b12_l2_k224_193 : OddCensus 486777830487640090174734030864384 1640597274979085701146368013114 ∧ GridScore 10000000 486777830487640090174734030864384 37079403 :=
  check_grid_node (m:=106) (d:=66) (Q:=3) (c:=258090293156432322746830454715) (depth:=4) b12_l2_k224_189.1 b12_l2_k224_192.2 (by decide)
private theorem b12_l2_k224_194 : OddCensus 649037107316853453566312041152512 2287367540193428498909271238008 ∧ GridScore 10000000 649037107316853453566312041152512 37091151 :=
  check_grid_node (m:=102) (d:=64) (Q:=64) (c:=14487312663767496200035362975) (depth:=4) b12_l2_k224_191.1 b12_l2_k224_193.2 (by decide)
private theorem b12_l2_k224_195 : OddCensus 973555660975280180349468061728768 3047583465292441168466173569588 ∧ GridScore 10000000 973555660975280180349468061728768 37106803 :=
  check_grid_node (m:=107) (d:=67) (Q:=3) (c:=412174050264750127371803860515) (depth:=4) b12_l2_k224_192.1 b12_l2_k224_194.2 (by decide)
private theorem b12_l2_k224_196 : OddCensus 1298074214633706907132624082305024 4465248466054499644495914654504 ∧ GridScore 10000000 1298074214633706907132624082305024 37118270 :=
  check_grid_node (m:=102) (d:=64) (Q:=128) (c:=14487312663767496200035362975) (depth:=4) b12_l2_k224_193.1 b12_l2_k224_195.2 (by decide)
private theorem b12_l2_k224_197 : OddCensus 1947111321950560360698936123457536 5994487830431801185174185700128 ∧ GridScore 10000000 1947111321950560360698936123457536 37133664 :=
  check_grid_node (m:=108) (d:=68) (Q:=3) (c:=654629373949897261119923778465) (depth:=4) b12_l2_k224_195.1 b12_l2_k224_196.2 (by decide)
private theorem b12_l2_k224_198 : OddCensus 2596148429267413814265248164610048 8664041066151694474428644217003 ∧ GridScore 10000000 2596148429267413814265248164610048 37144789 :=
  check_grid_node (m:=102) (d:=64) (Q:=256) (c:=14487312663767496200035362975) (depth:=4) b12_l2_k224_195.1 b12_l2_k224_197.2 (by decide)
private theorem b12_l2_k224_199 : OddCensus 3894222643901120721397872246915072 11122363158877054984413035433930 ∧ GridScore 10000000 3894222643901120721397872246915072 37159070 :=
  check_grid_node (m:=109) (d:=68) (Q:=3) (c:=1740356140500946377123699801285) (depth:=4) b12_l2_k224_195.1 b12_l2_k224_198.2 (by decide)
private theorem b12_l2_k224_200 : OddCensus 5192296858534827628530496329220096 16374076382490669312416647358043 ∧ GridScore 10000000 5192296858534827628530496329220096 37169582 :=
  check_grid_node (m:=107) (d:=67) (Q:=16) (c:=412174050264750127371803860515) (depth:=4) b12_l2_k224_197.1 b12_l2_k224_199.2 (by decide)
private theorem b12_l2_k224_201 : OddCensus 7788445287802241442795744493830144 21318546839135227837587825722043 ∧ GridScore 10000000 7788445287802241442795744493830144 37183269 :=
  check_grid_node (m:=110) (d:=69) (Q:=3) (c:=2774480803697160891066767799150) (depth:=4) b12_l2_k224_198.1 b12_l2_k224_200.2 (by decide)
private theorem b12_l2_k224_202 : OddCensus 10384593717069655257060992658440192 30104121818352355029151807691490 ∧ GridScore 10000000 10384593717069655257060992658440192 37192933 :=
  check_grid_node (m:=110) (d:=69) (Q:=4) (c:=2774480803697160891066767799150) (depth:=4) b12_l2_k224_199.1 b12_l2_k224_201.2 (by decide)
private theorem b12_l2_k224_203 : OddCensus 15576890575604482885591488987660288 41058216988446781155922503093347 ∧ GridScore 10000000 15576890575604482885591488987660288 37206113 :=
  check_grid_node (m:=111) (d:=70) (Q:=3) (c:=4399533845862640841548731795795) (depth:=4) b12_l2_k224_201.1 b12_l2_k224_202.2 (by decide)
private theorem b12_l2_k224_204 : OddCensus 20769187434139310514121985316880384 59282064158085827927065370237163 ∧ GridScore 10000000 20769187434139310514121985316880384 37215628 :=
  check_grid_node (m:=110) (d:=69) (Q:=8) (c:=2774480803697160891066767799150) (depth:=4) b12_l2_k224_201.1 b12_l2_k224_203.2 (by decide)
private theorem b12_l2_k224_205 : OddCensus 31153781151208965771182977975320576 75524690130199212831542596483065 ∧ GridScore 10000000 31153781151208965771182977975320576 37227750 :=
  check_grid_node (m:=112) (d:=70) (Q:=3) (c:=11732090255633708910796618122120) (depth:=4) b12_l2_k224_201.1 b12_l2_k224_204.2 (by decide)
private theorem b12_l2_k224_206 : OddCensus 41538374868278621028243970633760768 110657998739856214653298001371067 ∧ GridScore 10000000 41538374868278621028243970633760768 37236630 :=
  check_grid_node (m:=110) (d:=69) (Q:=16) (c:=2774480803697160891066767799150) (depth:=4) b12_l2_k224_203.1 b12_l2_k224_205.2 (by decide)
private theorem b12_l2_k224_207 : OddCensus 62307562302417931542365955950641152 149470503570574751143832044615391 ∧ GridScore 10000000 62307562302417931542365955950641152 37248625 :=
  check_grid_node (m:=112) (d:=70) (Q:=6) (c:=11732090255633708910796618122120) (depth:=4) b12_l2_k224_203.1 b12_l2_k224_206.2 (by decide)
private theorem b12_l2_k224_208 : OddCensus 83076749736557242056487941267521536 202807429445738883666552460393149 ∧ GridScore 10000000 83076749736557242056487941267521536 37256763 :=
  check_grid_node (m:=113) (d:=71) (Q:=4) (c:=18672199984318438125634054194360) (depth:=4) b12_l2_k224_205.1 b12_l2_k224_207.2 (by decide)
private theorem b12_l2_k224_209 : OddCensus 124615124604835863084731911901282304 292349263294455152807361679527153 ∧ GridScore 10000000 124615124604835863084731911901282304 37268494 :=
  check_grid_node (m:=112) (d:=70) (Q:=12) (c:=11732090255633708910796618122120) (depth:=4) b12_l2_k224_205.1 b12_l2_k224_208.2 (by decide)
private theorem b12_l2_k224_210 : OddCensus 166153499473114484112975882535043072 404035982201654092813851772435559 ∧ GridScore 10000000 166153499473114484112975882535043072 37276600 :=
  check_grid_node (m:=113) (d:=71) (Q:=8) (c:=18672199984318438125634054194360) (depth:=4) b12_l2_k224_207.1 b12_l2_k224_209.2 (by decide)
private theorem b12_l2_k224_211 : OddCensus 249230249209671726169463823802564608 566681102169908357450423584465571 ∧ GridScore 10000000 249230249209671726169463823802564608 37287969 :=
  check_grid_node (m:=115) (d:=72) (Q:=3) (c:=79067358460728269969981411656350) (depth:=4) b12_l2_k224_208.1 b12_l2_k224_210.2 (by decide)
private theorem b12_l2_k224_212 : OddCensus 332306998946228968225951765070086144 759052640784767279202397847197461 ∧ GridScore 10000000 332306998946228968225951765070086144 37295583 :=
  check_grid_node (m:=113) (d:=71) (Q:=16) (c:=18672199984318438125634054194360) (depth:=4) b12_l2_k224_209.1 b12_l2_k224_211.2 (by decide)
private theorem b12_l2_k224_213 : OddCensus 498460498419343452338927647605129216 1131783327649993040381594020580403 ∧ GridScore 10000000 498460498419343452338927647605129216 37306936 :=
  check_grid_node (m:=115) (d:=72) (Q:=6) (c:=79067358460728269969981411656350) (depth:=4) b12_l2_k224_210.1 b12_l2_k224_212.2 (by decide)
private theorem b12_l2_k224_214 : OddCensus 664613997892457936451903530140172288 1500087857150532610240495919806187 ∧ GridScore 10000000 664613997892457936451903530140172288 37314460 :=
  check_grid_node (m:=113) (d:=71) (Q:=32) (c:=18672199984318438125634054194360) (depth:=4) b12_l2_k224_211.1 b12_l2_k224_213.2 (by decide)
private theorem b12_l2_k224_215 : OddCensus 996920996838686904677855295210258432 2123410012301047294123244907201717 ∧ GridScore 10000000 996920996838686904677855295210258432 37325110 :=
  check_grid_node (m:=117) (d:=73) (Q:=3) (c:=334091590606788318814628804171850) (depth:=4) b12_l2_k224_211.1 b12_l2_k224_214.2 (by decide)
private theorem b12_l2_k224_216 : OddCensus 1329227995784915872903807060280344576 2956169257839394989016735403291607 ∧ GridScore 10000000 1329227995784915872903807060280344576 37332524 :=
  check_grid_node (m:=113) (d:=71) (Q:=64) (c:=18672199984318438125634054194360) (depth:=4) b12_l2_k224_213.1 b12_l2_k224_215.2 (by decide)
private theorem b12_l2_k224_217 : OddCensus 1993841993677373809355710590420516864 3942625641691515909155993164378123 ∧ GridScore 10000000 1993841993677373809355710590420516864 37342412 :=
  check_grid_node (m:=118) (d:=74) (Q:=3) (c:=532740644481094886758462147192950) (depth:=4) b12_l2_k224_214.1 b12_l2_k224_216.2 (by decide)
private theorem b12_l2_k224_218 : OddCensus 2658455991569831745807614120560689152 5772181872679851191393527672624125 ∧ GridScore 10000000 2658455991569831745807614120560689152 37349650 :=
  check_grid_node (m:=113) (d:=71) (Q:=128) (c:=18672199984318438125634054194360) (depth:=4) b12_l2_k224_215.1 b12_l2_k224_217.2 (by decide)
private theorem b12_l2_k224_219 : OddCensus 3987683987354747618711421180841033728 7758303448367020420111324562319259 ∧ GridScore 10000000 3987683987354747618711421180841033728 37359378 :=
  check_grid_node (m:=119) (d:=75) (Q:=3) (c:=845281822576670553656759940212814) (depth:=4) b12_l2_k224_217.1 b12_l2_k224_218.2 (by decide)
private theorem b12_l2_k224_220 : OddCensus 5316911983139663491615228241121378304 11197741782677277146751555407252911 ∧ GridScore 10000000 5316911983139663491615228241121378304 37366399 :=
  check_grid_node (m:=113) (d:=71) (Q:=256) (c:=18672199984318438125634054194360) (depth:=4) b12_l2_k224_217.1 b12_l2_k224_219.2 (by decide)
private theorem b12_l2_k224_221 : OddCensus 7975367974709495237422842361682067456 14403336750630910383332072151420283 ∧ GridScore 10000000 7975367974709495237422842361682067456 37375429 :=
  check_grid_node (m:=120) (d:=75) (Q:=3) (c:=2254084860204454809751359840567504) (depth:=4) b12_l2_k224_217.1 b12_l2_k224_220.2 (by decide)
private theorem b12_l2_k224_222 : OddCensus 10633823966279326983230456482242756608 21192261263342428564146559407464907 ∧ GridScore 10000000 10633823966279326983230456482242756608 37382073 :=
  check_grid_node (m:=118) (d:=74) (Q:=16) (c:=532740644481094886758462147192950) (depth:=4) b12_l2_k224_219.1 b12_l2_k224_221.2 (by decide)
private theorem b12_l2_k224_223 : OddCensus 15950735949418990474845684723364134912 28679725666245809368463482536403579 ∧ GridScore 10000000 15950735949418990474845684723364134912 37391064 :=
  check_grid_node (m:=120) (d:=75) (Q:=6) (c:=2254084860204454809751359840567504) (depth:=4) b12_l2_k224_219.1 b12_l2_k224_222.2 (by decide)
private theorem b12_l2_k224_224 : OddCensus 21267647932558653966460912964485513216 38996558999455650943808313655009660 ∧ GridScore 10000000 21267647932558653966460912964485513216 37397177 :=
  check_grid_node (m:=121) (d:=76) (Q:=4) (c:=3588740369536039894472559746166684) (depth:=4) b12_l2_k224_221.1 b12_l2_k224_223.2 (by decide)
private theorem b12_l2_k224_225 : OddCensus 31901471898837980949691369446728269824 56246181186388488280036388099588923 ∧ GridScore 10000000 31901471898837980949691369446728269824 37405993 :=
  check_grid_node (m:=120) (d:=75) (Q:=12) (c:=2254084860204454809751359840567504) (depth:=4) b12_l2_k224_221.1 b12_l2_k224_224.2 (by decide)
private theorem b12_l2_k224_226 : OddCensus 42535295865117307932921825928971026432 77866170163895290489415965543582333 ∧ GridScore 10000000 42535295865117307932921825928971026432 37412096 :=
  check_grid_node (m:=121) (d:=76) (Q:=8) (c:=3588740369536039894472559746166684) (depth:=4) b12_l2_k224_223.1 b12_l2_k224_225.2 (by decide)
private theorem b12_l2_k224_227 : OddCensus 63802943797675961899382738893456539648 109284911222572711181188235390323130 ∧ GridScore 10000000 63802943797675961899382738893456539648 37420661 :=
  check_grid_node (m:=123) (d:=77) (Q:=3) (c:=15204019758683742139033097558152812) (depth:=4) b12_l2_k224_224.1 b12_l2_k224_226.2 (by decide)
private theorem b12_l2_k224_228 : OddCensus 85070591730234615865843651857942052864 146421329432079203668449273612749972 ∧ GridScore 10000000 85070591730234615865843651857942052864 37426399 :=
  check_grid_node (m:=121) (d:=76) (Q:=16) (c:=3588740369536039894472559746166684) (depth:=4) b12_l2_k224_225.1 b12_l2_k224_227.2 (by decide)
private theorem b12_l2_k224_229 : OddCensus 127605887595351923798765477786913079296 218442874610129410964175809014209273 ∧ GridScore 10000000 127605887595351923798765477786913079296 37434959 :=
  check_grid_node (m:=123) (d:=77) (Q:=6) (c:=15204019758683742139033097558152812) (depth:=4) b12_l2_k224_226.1 b12_l2_k224_228.2 (by decide)
private theorem b12_l2_k224_230 : OddCensus 170141183460469231731687303715884105728 289635207713954141958014006416645228 ∧ GridScore 10000000 170141183460469231731687303715884105728 37440634 :=
  check_grid_node (m:=121) (d:=76) (Q:=32) (c:=3588740369536039894472559746166684) (depth:=4) b12_l2_k224_227.1 b12_l2_k224_229.2 (by decide)
private theorem b12_l2_k224_231 : OddCensus 255211775190703847597530955573826158592 409960460802812165085844411795584366 ∧ GridScore 10000000 255211775190703847597530955573826158592 37448666 :=
  check_grid_node (m:=125) (d:=78) (Q:=3) (c:=64283225930059466217952267362621000) (depth:=4) b12_l2_k224_227.1 b12_l2_k224_230.2 (by decide)
private theorem b12_l2_k224_232 : OddCensus 340282366920938463463374607431768211456 570945726843284025664335270565657010 ∧ GridScore 10000000 340282366920938463463374607431768211456 37454259 :=
  check_grid_node (m:=121) (d:=76) (Q:=64) (c:=3588740369536039894472559746166684) (depth:=4) b12_l2_k224_229.1 b12_l2_k224_231.2 (by decide)
private theorem b12_l2_k224_233 : OddCensus 510423550381407695195061911147652317184 761898000254330723025687152758738932 ∧ GridScore 10000000 510423550381407695195061911147652317184 37461723 :=
  check_grid_node (m:=126) (d:=79) (Q:=3) (c:=102527676799841680296987160603674000) (depth:=4) b12_l2_k224_230.1 b12_l2_k224_232.2 (by decide)
private theorem b12_l2_k224_234 : OddCensus 680564733841876926926749214863536422912 1114966165269121394486163334898479840 ∧ GridScore 10000000 680564733841876926926749214863536422912 37467184 :=
  check_grid_node (m:=121) (d:=76) (Q:=128) (c:=3588740369536039894472559746166684) (depth:=4) b12_l2_k224_231.1 b12_l2_k224_233.2 (by decide)
private theorem b12_l2_k224_235 : OddCensus 1020847100762815390390123822295304634368 1500616808214789514625695141113302606 ∧ GridScore 10000000 1020847100762815390390123822295304634368 37474534 :=
  check_grid_node (m:=127) (d:=80) (Q:=3) (c:=162762686919748667471467117458332475) (depth:=4) b12_l2_k224_233.1 b12_l2_k224_234.2 (by decide)
private theorem b12_l2_k224_236 : OddCensus 1361129467683753853853498429727072845824 2163711668437340934972832918463333421 ∧ GridScore 10000000 1361129467683753853853498429727072845824 37479833 :=
  check_grid_node (m:=121) (d:=76) (Q:=256) (c:=3588740369536039894472559746166684) (depth:=4) b12_l2_k224_233.1 b12_l2_k224_235.2 (by decide)
private theorem b12_l2_k224_237 : OddCensus 2041694201525630780780247644590609268736 2784114701503981289405661501762725556 ∧ GridScore 10000000 2041694201525630780780247644590609268736 37486652 :=
  check_grid_node (m:=128) (d:=80) (Q:=3) (c:=434033831785996446590578979888886600) (depth:=4) b12_l2_k224_233.1 b12_l2_k224_236.2 (by decide)
private theorem b12_l2_k224_238 : OddCensus 2722258935367507707706996859454145691648 4098062167186860710497897445994817978 ∧ GridScore 10000000 2722258935367507707706996859454145691648 37491670 :=
  check_grid_node (m:=126) (d:=79) (Q:=16) (c:=102527676799841680296987160603674000) (depth:=4) b12_l2_k224_235.1 b12_l2_k224_237.2 (by decide)
private theorem b12_l2_k224_239 : OddCensus 4083388403051261561560495289181218537472 5336682741106830023757696956470546621 ∧ GridScore 10000000 4083388403051261561560495289181218537472 37498205 :=
  check_grid_node (m:=129) (d:=81) (Q:=3) (c:=691239065436957303829440597600819400) (depth:=4) b12_l2_k224_236.1 b12_l2_k224_238.2 (by decide)
private theorem b12_l2_k224_240 : OddCensus 5444517870735015415413993718908291383296 7543571310508214922582957558773545356 ∧ GridScore 10000000 5444517870735015415413993718908291383296 37502824 :=
  check_grid_node (m:=129) (d:=81) (Q:=4) (c:=691239065436957303829440597600819400) (depth:=4) b12_l2_k224_237.1 b12_l2_k224_239.2 (by decide)
private theorem b12_l2_k224_241 : OddCensus 8166776806102523123120990578362437074944 10295253956449617748960153001104718779 ∧ GridScore 10000000 8166776806102523123120990578362437074944 37509128 :=
  check_grid_node (m:=130) (d:=82) (Q:=3) (c:=1095866811058590847534478996196421000) (depth:=4) b12_l2_k224_239.1 b12_l2_k224_240.2 (by decide)
private theorem b12_l2_k224_242 : OddCensus 10889035741470030830827987437816582766592 14855595959115297290112289070492186221 ∧ GridScore 10000000 10889035741470030830827987437816582766592 37513676 :=
  check_grid_node (m:=129) (d:=81) (Q:=8) (c:=691239065436957303829440597600819400) (depth:=4) b12_l2_k224_239.1 b12_l2_k224_241.2 (by decide)
private theorem b12_l2_k224_243 : OddCensus 16333553612205046246241981156724874149888 18936191491905893508945522410295433821 ∧ GridScore 10000000 16333553612205046246241981156724874149888 37519473 :=
  check_grid_node (m:=131) (d:=82) (Q:=3) (c:=2929766372421946959735035683708799000) (depth:=4) b12_l2_k224_239.1 b12_l2_k224_242.2 (by decide)
private theorem b12_l2_k224_244 : OddCensus 21778071482940061661655974875633165533184 27746594856131807737276905210144391379 ∧ GridScore 10000000 21778071482940061661655974875633165533184 37523720 :=
  check_grid_node (m:=129) (d:=81) (Q:=16) (c:=691239065436957303829440597600819400) (depth:=4) b12_l2_k224_241.1 b12_l2_k224_243.2 (by decide)
private theorem b12_l2_k224_245 : OddCensus 32667107224410092492483962313449748299776 37494271458047744719335803908754493179 ∧ GridScore 10000000 32667107224410092492483962313449748299776 37529459 :=
  check_grid_node (m:=131) (d:=82) (Q:=6) (c:=2929766372421946959735035683708799000) (depth:=4) b12_l2_k224_241.1 b12_l2_k224_244.2 (by decide)
private theorem b12_l2_k224_246 : OddCensus 43556142965880123323311949751266331066368 50912265695053546413400484847916183443 ∧ GridScore 10000000 43556142965880123323311949751266331066368 37533356 :=
  check_grid_node (m:=132) (d:=83) (Q:=4) (c:=4659387483851771068494273617464596000) (depth:=4) b12_l2_k224_243.1 b12_l2_k224_245.2 (by decide)
private theorem b12_l2_k224_247 : OddCensus 65334214448820184984967924626899496599552 73334226495102147449696824225594982621 ∧ GridScore 10000000 65334214448820184984967924626899496599552 37538969 :=
  check_grid_node (m:=131) (d:=82) (Q:=12) (c:=2929766372421946959735035683708799000) (depth:=4) b12_l2_k224_243.1 b12_l2_k224_246.2 (by decide)
private theorem b12_l2_k224_248 : OddCensus 87112285931760246646623899502532662132736 101446419864343050528245728783995992423 ∧ GridScore 10000000 87112285931760246646623899502532662132736 37542851 :=
  check_grid_node (m:=132) (d:=83) (Q:=8) (c:=4659387483851771068494273617464596000) (depth:=4) b12_l2_k224_245.1 b12_l2_k224_247.2 (by decide)
private theorem b12_l2_k224_249 : OddCensus 130668428897640369969935849253798993199104 142363365533320333990785827673300859707 ∧ GridScore 10000000 130668428897640369969935849253798993199104 37548299 :=
  check_grid_node (m:=134) (d:=84) (Q:=3) (c:=19771334223144348567310701050108102360) (depth:=4) b12_l2_k224_246.1 b12_l2_k224_248.2 (by decide)
private theorem b12_l2_k224_250 : OddCensus 174224571863520493293247799005065324265472 190579831906643541432698353163537731235 ∧ GridScore 10000000 174224571863520493293247799005065324265472 37551946 :=
  check_grid_node (m:=132) (d:=83) (Q:=16) (c:=4659387483851771068494273617464596000) (depth:=4) b12_l2_k224_247.1 b12_l2_k224_249.2 (by decide)
private theorem b12_l2_k224_251 : OddCensus 261336857795280739939871698507597986398208 284348619540876625683016414434765344951 ∧ GridScore 10000000 261336857795280739939871698507597986398208 37557387 :=
  check_grid_node (m:=134) (d:=84) (Q:=6) (c:=19771334223144348567310701050108102360) (depth:=4) b12_l2_k224_248.1 b12_l2_k224_250.2 (by decide)
private theorem b12_l2_k224_252 : OddCensus 348449143727040986586495598010130648530944 376854576356403121956788885549186356935 ∧ GridScore 10000000 348449143727040986586495598010130648530944 37560993 :=
  check_grid_node (m:=132) (d:=83) (Q:=32) (c:=4659387483851771068494273617464596000) (depth:=4) b12_l2_k224_249.1 b12_l2_k224_251.2 (by decide)
private theorem b12_l2_k224_253 : OddCensus 522673715590561479879743397015195972796416 533891958686715493290704667736348955685 ∧ GridScore 10000000 522673715590561479879743397015195972796416 37566101 :=
  check_grid_node (m:=136) (d:=85) (Q:=3) (c:=83737415533317240990962969153399021760) (depth:=4) b12_l2_k224_249.1 b12_l2_k224_252.2 (by decide)
private theorem b12_l2_k224_254 : OddCensus 696898287454081973172991196020261297061888 742672349785992983980204209373996089533 ∧ GridScore 10000000 696898287454081973172991196020261297061888 37569654 :=
  check_grid_node (m:=132) (d:=83) (Q:=64) (c:=4659387483851771068494273617464596000) (depth:=4) b12_l2_k224_251.1 b12_l2_k224_253.2 (by decide)
private theorem b12_l2_k224_255 : OddCensus 1045347431181122959759486794030391945592832 991788757834120844722751795488626826695 ∧ GridScore 10000000 1045347431181122959759486794030391945592832 37574398 :=
  check_grid_node (m:=137) (d:=86) (Q:=3) (c:=133395650326330953671650311325763557920) (depth:=4) b12_l2_k224_252.1 b12_l2_k224_254.2 (by decide)
private theorem b12_l2_k224_256 : OddCensus 1393796574908163946345982392040522594123776 1450539419176948209885080257614810444849 ∧ GridScore 10000000 1393796574908163946345982392040522594123776 37577868 :=
  check_grid_node (m:=132) (d:=83) (Q:=128) (c:=4659387483851771068494273617464596000) (depth:=4) b12_l2_k224_253.1 b12_l2_k224_255.2 (by decide)
private theorem b12_l2_k224_257 : OddCensus 2090694862362245919518973588060783891185664 1953926561747075636245329527911322417095 ∧ GridScore 10000000 2090694862362245919518973588060783891185664 37582541 :=
  check_grid_node (m:=138) (d:=87) (Q:=3) (c:=211593100517628409272272907620176678080) (depth:=4) b12_l2_k224_255.1 b12_l2_k224_256.2 (by decide)
private theorem b12_l2_k224_258 : OddCensus 2787593149816327892691964784081045188247552 2814424987413537060276684654433009555149 ∧ GridScore 10000000 2787593149816327892691964784081045188247552 37585907 :=
  check_grid_node (m:=132) (d:=83) (Q:=256) (c:=4659387483851771068494273617464596000) (depth:=4) b12_l2_k224_255.1 b12_l2_k224_257.2 (by decide)
private theorem b12_l2_k224_259 : OddCensus 4181389724724491839037947176121567782371328 3626865239504046398279707143364244923815 ∧ GridScore 10000000 4181389724724491839037947176121567782371328 37590244 :=
  check_grid_node (m:=139) (d:=87) (Q:=3) (c:=565604634075968247862421810753933812560) (depth:=4) b12_l2_k224_255.1 b12_l2_k224_258.2 (by decide)
private theorem b12_l2_k224_260 : OddCensus 5575186299632655785383929568162090376495104 5336064559874523111458125532578245000775 ∧ GridScore 10000000 5575186299632655785383929568162090376495104 37593435 :=
  check_grid_node (m:=137) (d:=86) (Q:=16) (c:=133395650326330953671650311325763557920) (depth:=4) b12_l2_k224_257.1 b12_l2_k224_259.2 (by decide)
private theorem b12_l2_k224_261 : OddCensus 8362779449448983678075894352243135564742656 7224079525086926743359240223662558611335 ∧ GridScore 10000000 8362779449448983678075894352243135564742656 37597755 :=
  check_grid_node (m:=139) (d:=87) (Q:=6) (c:=565604634075968247862421810753933812560) (depth:=4) b12_l2_k224_257.1 b12_l2_k224_260.2 (by decide)
private theorem b12_l2_k224_262 : OddCensus 11150372599265311570767859136324180752990208 9828940136495259384932705188205714560695 ∧ GridScore 10000000 11150372599265311570767859136324180752990208 37600694 :=
  check_grid_node (m:=140) (d:=88) (Q:=4) (c:=899825554211767667053852880744894701800) (depth:=4) b12_l2_k224_259.1 b12_l2_k224_261.2 (by decide)
private theorem b12_l2_k224_263 : OddCensus 16725558898897967356151788704486271129485312 14167171166183748612507528534866717312295 ∧ GridScore 10000000 16725558898897967356151788704486271129485312 37604930 :=
  check_grid_node (m:=139) (d:=87) (Q:=12) (c:=565604634075968247862421810753933812560) (depth:=4) b12_l2_k224_259.1 b12_l2_k224_262.2 (by decide)
private theorem b12_l2_k224_264 : OddCensus 22300745198530623141535718272648361505980416 19628229319069352716665236313345497885095 ∧ GridScore 10000000 22300745198530623141535718272648361505980416 37607864 :=
  check_grid_node (m:=140) (d:=88) (Q:=8) (c:=899825554211767667053852880744894701800) (depth:=4) b12_l2_k224_261.1 b12_l2_k224_263.2 (by decide)
private theorem b12_l2_k224_265 : OddCensus 33451117797795934712303577408972542258970624 27562130129703364862962544650422051620907 ∧ GridScore 10000000 33451117797795934712303577408972542258970624 37611984 :=
  check_grid_node (m:=142) (d:=89) (Q:=3) (c:=3819441858475304691488709429356430298800) (depth:=4) b12_l2_k224_262.1 b12_l2_k224_264.2 (by decide)
private theorem b12_l2_k224_266 : OddCensus 44601490397061246283071436545296723011960832 36908112455151529563568521365952105980855 ∧ GridScore 10000000 44601490397061246283071436545296723011960832 37614743 :=
  check_grid_node (m:=140) (d:=88) (Q:=16) (c:=899825554211767667053852880744894701800) (depth:=4) b12_l2_k224_263.1 b12_l2_k224_265.2 (by decide)
private theorem b12_l2_k224_267 : OddCensus 66902235595591869424607154817945084517941248 55094609305485563672724915237778172005519 ∧ GridScore 10000000 66902235595591869424607154817945084517941248 37618861 :=
  check_grid_node (m:=142) (d:=89) (Q:=6) (c:=3819441858475304691488709429356430298800) (depth:=4) b12_l2_k224_264.1 b12_l2_k224_266.2 (by decide)
private theorem b12_l2_k224_268 : OddCensus 89202980794122492566142873090593446023921664 73044012707638926765084530312592828958027 ∧ GridScore 10000000 89202980794122492566142873090593446023921664 37621591 :=
  check_grid_node (m:=140) (d:=88) (Q:=32) (c:=899825554211767667053852880744894701800) (depth:=4) b12_l2_k224_265.1 b12_l2_k224_267.2 (by decide)
private theorem b12_l2_k224_269 : OddCensus 133804471191183738849214309635890169035882496 103471917872306269693032764822631574475627 ∧ GridScore 10000000 133804471191183738849214309635890169035882496 37625458 :=
  check_grid_node (m:=144) (d:=90) (Q:=3) (c:=16183116615169439137270679952532430599360) (depth:=4) b12_l2_k224_265.1 b12_l2_k224_268.2 (by decide)
private theorem b12_l2_k224_270 : OddCensus 178405961588244985132285746181186892047843328 143991016162359616481417887213839236800799 ∧ GridScore 10000000 178405961588244985132285746181186892047843328 37628149 :=
  check_grid_node (m:=140) (d:=88) (Q:=64) (c:=899825554211767667053852880744894701800) (depth:=4) b12_l2_k224_267.1 b12_l2_k224_269.2 (by decide)
private theorem b12_l2_k224_271 : OddCensus 267608942382367477698428619271780338071764992 192373606633731768979702770914377451489337 ∧ GridScore 10000000 267608942382367477698428619271780338071764992 37631744 :=
  check_grid_node (m:=145) (d:=91) (Q:=3) (c:=25786284716478776647299435089200026779200) (depth:=4) b12_l2_k224_268.1 b12_l2_k224_270.2 (by decide)
private theorem b12_l2_k224_272 : OddCensus 356811923176489970264571492362373784095686656 281264731586054375310418708774753704066187 ∧ GridScore 10000000 356811923176489970264571492362373784095686656 37634372 :=
  check_grid_node (m:=140) (d:=88) (Q:=128) (c:=899825554211767667053852880744894701800) (depth:=4) b12_l2_k224_269.1 b12_l2_k224_271.2 (by decide)
private theorem b12_l2_k224_273 : OddCensus 535217884764734955396857238543560676143529984 379280033005077416547553121803723943036839 ∧ GridScore 10000000 535217884764734955396857238543560676143529984 37637916 :=
  check_grid_node (m:=146) (d:=92) (Q:=3) (c:=40921712702238058592453451337208738149600) (depth:=4) b12_l2_k224_271.1 b12_l2_k224_272.2 (by decide)
private theorem b12_l2_k224_274 : OddCensus 713623846352979940529142984724747568191373312 545891875762230909218923659470341220791497 ∧ GridScore 10000000 713623846352979940529142984724747568191373312 37640466 :=
  check_grid_node (m:=140) (d:=88) (Q:=256) (c:=899825554211767667053852880744894701800) (depth:=4) b12_l2_k224_271.1 b12_l2_k224_273.2 (by decide)
private theorem b12_l2_k224_275 : OddCensus 1070435769529469910793714477087121352287059968 703617953764684889092875018329596587357577 ∧ GridScore 10000000 1070435769529469910793714477087121352287059968 37643753 :=
  check_grid_node (m:=147) (d:=92) (Q:=3) (c:=109372577585981720238011951755812445599840) (depth:=4) b12_l2_k224_271.1 b12_l2_k224_274.2 (by decide)
private theorem b12_l2_k224_276 : OddCensus 1427247692705959881058285969449495136382746624 1035592799598588048727953445113539366959044 ∧ GridScore 10000000 1427247692705959881058285969449495136382746624 37646172 :=
  check_grid_node (m:=145) (d:=91) (Q:=16) (c:=25786284716478776647299435089200026779200) (depth:=4) b12_l2_k224_273.1 b12_l2_k224_275.2 (by decide)
private theorem b12_l2_k224_277 : OddCensus 2140871539058939821587428954174242704574119936 1348827114193672407427177522641740444573993 ∧ GridScore 10000000 2140871539058939821587428954174242704574119936 37649323 :=
  check_grid_node (m:=148) (d:=93) (Q:=3) (c:=174055284760487038658341600643658515578240) (depth:=4) b12_l2_k224_274.1 b12_l2_k224_276.2 (by decide)
private theorem b12_l2_k224_278 : OddCensus 2854495385411919762116571938898990272765493248 1908020811411847136405255813086695423031321 ∧ GridScore 10000000 2854495385411919762116571938898990272765493248 37651552 :=
  check_grid_node (m:=148) (d:=93) (Q:=4) (c:=174055284760487038658341600643658515578240) (depth:=4) b12_l2_k224_275.1 b12_l2_k224_277.2 (by decide)
private theorem b12_l2_k224_279 : OddCensus 4281743078117879643174857908348485409148239872 2605409280737671479424679480791954720167457 ∧ GridScore 10000000 4281743078117879643174857908348485409148239872 37654595 :=
  check_grid_node (m:=149) (d:=94) (Q:=3) (c:=275896142865027327235030835062820412991040) (depth:=4) b12_l2_k224_277.1 b12_l2_k224_278.2 (by decide)
private theorem b12_l2_k224_280 : OddCensus 5708990770823839524233143877797980545530986496 3757632829487996902051939112155938115921481 ∧ GridScore 10000000 5708990770823839524233143877797980545530986496 37656789 :=
  check_grid_node (m:=148) (d:=93) (Q:=8) (c:=174055284760487038658341600643658515578240) (depth:=4) b12_l2_k224_277.1 b12_l2_k224_279.2 (by decide)
private theorem b12_l2_k224_281 : OddCensus 8563486156235759286349715816696970818296479744 4791678156137526549037372338307213149333933 ∧ GridScore 10000000 8563486156235759286349715816696970818296479744 37659587 :=
  check_grid_node (m:=150) (d:=94) (Q:=3) (c:=739007525531323197950975451061126106226000) (depth:=4) b12_l2_k224_277.1 b12_l2_k224_280.2 (by decide)
private theorem b12_l2_k224_282 : OddCensus 11417981541647679048466287755595961091061972992 7021553092110599719570075728234650450971185 ∧ GridScore 10000000 11417981541647679048466287755595961091061972992 37661637 :=
  check_grid_node (m:=148) (d:=93) (Q:=16) (c:=174055284760487038658341600643658515578240) (depth:=4) b12_l2_k224_279.1 b12_l2_k224_281.2 (by decide)
private theorem b12_l2_k224_283 : OddCensus 17126972312471518572699431633393941636592959488 9491111364625379762645069112122900129687337 ∧ GridScore 10000000 17126972312471518572699431633393941636592959488 37664408 :=
  check_grid_node (m:=150) (d:=94) (Q:=6) (c:=739007525531323197950975451061126106226000) (depth:=4) b12_l2_k224_279.1 b12_l2_k224_282.2 (by decide)
private theorem b12_l2_k224_284 : OddCensus 22835963083295358096932575511191922182123945984 12895283622465832975716870556777323432321108 ∧ GridScore 10000000 22835963083295358096932575511191922182123945984 37666291 :=
  check_grid_node (m:=151) (d:=95) (Q:=4) (c:=1174633014265576872532603085370842547790800) (depth:=4) b12_l2_k224_281.1 b12_l2_k224_283.2 (by decide)
private theorem b12_l2_k224_285 : OddCensus 34253944624943037145398863266787883273185918976 18563082323912943115478151600969103968373693 ∧ GridScore 10000000 34253944624943037145398863266787883273185918976 37669001 :=
  check_grid_node (m:=150) (d:=94) (Q:=12) (c:=739007525531323197950975451061126106226000) (depth:=4) b12_l2_k224_281.1 b12_l2_k224_284.2 (by decide)
private theorem b12_l2_k224_286 : OddCensus 45671926166590716193865151022383844364247891968 25698322297281992616004065549063120695661687 ∧ GridScore 10000000 45671926166590716193865151022383844364247891968 37670877 :=
  check_grid_node (m:=151) (d:=95) (Q:=8) (c:=1174633014265576872532603085370842547790800) (depth:=4) b12_l2_k224_283.1 b12_l2_k224_285.2 (by decide)
private theorem b12_l2_k224_287 : OddCensus 68507889249886074290797726533575766546371837952 36078334114811309286175676862095906101715542 ∧ GridScore 10000000 68507889249886074290797726533575766546371837952 37673511 :=
  check_grid_node (m:=153) (d:=96) (Q:=3) (c:=4992190310628701708263563112826080828110900) (depth:=4) b12_l2_k224_284.1 b12_l2_k224_286.2 (by decide)
private theorem b12_l2_k224_288 : OddCensus 91343852333181432387730302044767688728495783936 48276302367116733346636311735359508339326668 ∧ GridScore 10000000 91343852333181432387730302044767688728495783936 37675273 :=
  check_grid_node (m:=151) (d:=95) (Q:=16) (c:=1174633014265576872532603085370842547790800) (depth:=4) b12_l2_k224_285.1 b12_l2_k224_287.2 (by decide)
private theorem b12_l2_k224_289 : OddCensus 137015778499772148581595453067151533092743675904 72064423281972945236921678159700286034450555 ∧ GridScore 10000000 137015778499772148581595453067151533092743675904 37677903 :=
  check_grid_node (m:=153) (d:=96) (Q:=6) (c:=4992190310628701708263563112826080828110900) (depth:=4) b12_l2_k224_286.1 b12_l2_k224_288.2 (by decide)
private theorem b12_l2_k224_290 : OddCensus 182687704666362864775460604089535377456991567872 95504774201218889748491997130876714843621492 ∧ GridScore 10000000 182687704666362864775460604089535377456991567872 37679646 :=
  check_grid_node (m:=151) (d:=95) (Q:=32) (c:=1174633014265576872532603085370842547790800) (depth:=4) b12_l2_k224_287.1 b12_l2_k224_289.2 (by decide)
private theorem b12_l2_k224_291 : OddCensus 274031556999544297163190906134303066185487351808 135383976446389006387161115181080028270509272 ∧ GridScore 10000000 274031556999544297163190906134303066185487351808 37682117 :=
  check_grid_node (m:=155) (d:=97) (Q:=3) (c:=21180871438803254492757065677774360001245500) (depth:=4) b12_l2_k224_287.1 b12_l2_k224_290.2 (by decide)
private theorem b12_l2_k224_292 : OddCensus 365375409332725729550921208179070754913983135744 188216101632678670685994485957771866757266730 ∧ GridScore 10000000 365375409332725729550921208179070754913983135744 37683835 :=
  check_grid_node (m:=151) (d:=95) (Q:=64) (c:=1174633014265576872532603085370842547790800) (depth:=4) b12_l2_k224_289.1 b12_l2_k224_291.2 (by decide)
private theorem b12_l2_k224_293 : OddCensus 548063113999088594326381812268606132370974703616 251599745843118198652683007858874857651147908 ∧ GridScore 10000000 548063113999088594326381812268606132370974703616 37686131 :=
  check_grid_node (m:=156) (d:=98) (Q:=3) (c:=33716489229115384702756145364620409797901000) (depth:=4) b12_l2_k224_290.1 b12_l2_k224_292.2 (by decide)
private theorem b12_l2_k224_294 : OddCensus 730750818665451459101842416358141509827966271488 367687333147800457285306730777223189716141622 ∧ GridScore 10000000 730750818665451459101842416358141509827966271488 37687809 :=
  check_grid_node (m:=151) (d:=95) (Q:=128) (c:=1174633014265576872532603085370842547790800) (depth:=4) b12_l2_k224_291.1 b12_l2_k224_293.2 (by decide)
private theorem b12_l2_k224_295 : OddCensus 1096126227998177188652763624537212264741949407232 496130528027415521407157675361917793341900132 ∧ GridScore 10000000 1096126227998177188652763624537212264741949407232 37690073 :=
  check_grid_node (m:=157) (d:=99) (Q:=3) (c:=53469583929001165639724392143892973113843000) (depth:=4) b12_l2_k224_293.1 b12_l2_k224_294.2 (by decide)
private theorem b12_l2_k224_296 : OddCensus 1461501637330902918203684832716283019655932542976 713505257423831664973414406311671143781416883 ∧ GridScore 10000000 1461501637330902918203684832716283019655932542976 37691701 :=
  check_grid_node (m:=151) (d:=95) (Q:=256) (c:=1174633014265576872532603085370842547790800) (depth:=4) b12_l2_k224_293.1 b12_l2_k224_295.2 (by decide)
private theorem b12_l2_k224_297 : OddCensus 2192252455996354377305527249074424529483898814464 920763402474991030952050415738140853406623918 ∧ GridScore 10000000 2192252455996354377305527249074424529483898814464 37693802 :=
  check_grid_node (m:=158) (d:=99) (Q:=3) (c:=143189733233596341882651762012459148338766000) (depth:=4) b12_l2_k224_293.1 b12_l2_k224_296.2 (by decide)
private theorem b12_l2_k224_298 : OddCensus 2923003274661805836407369665432566039311865085952 1354652872057861720380208234365907578783295420 ∧ GridScore 10000000 2923003274661805836407369665432566039311865085952 37695347 :=
  check_grid_node (m:=156) (d:=98) (Q:=16) (c:=33716489229115384702756145364620409797901000) (depth:=4) b12_l2_k224_295.1 b12_l2_k224_297.2 (by decide)
private theorem b12_l2_k224_299 : OddCensus 4384504911992708754611054498148849058967797628928 1834457841291161186005892491120449784852852152 ∧ GridScore 10000000 4384504911992708754611054498148849058967797628928 37697439 :=
  check_grid_node (m:=158) (d:=99) (Q:=6) (c:=143189733233596341882651762012459148338766000) (depth:=4) b12_l2_k224_295.1 b12_l2_k224_298.2 (by decide)
private theorem b12_l2_k224_300 : OddCensus 5846006549323611672814739330865132078623730171904 2497167501645782536032597786483297991032677540 ∧ GridScore 10000000 5846006549323611672814739330865132078623730171904 37698863 :=
  check_grid_node (m:=159) (d:=100) (Q:=4) (c:=227671675841418183593416301599810045858637940) (depth:=4) b12_l2_k224_297.1 b12_l2_k224_299.2 (by decide)
private theorem b12_l2_k224_301 : OddCensus 8769009823985417509222108996297698117935595257856 3597418029002482360149520047255204836428527958 ∧ GridScore 10000000 8769009823985417509222108996297698117935595257856 37700915 :=
  check_grid_node (m:=158) (d:=99) (Q:=12) (c:=143189733233596341882651762012459148338766000) (depth:=4) b12_l2_k224_297.1 b12_l2_k224_300.2 (by decide)
private theorem b12_l2_k224_302 : OddCensus 11692013098647223345629478661730264157247460343808 4987266039632744196166987232610764060104959396 ∧ GridScore 10000000 11692013098647223345629478661730264157247460343808 37702337 :=
  check_grid_node (m:=159) (d:=100) (Q:=8) (c:=227671675841418183593416301599810045858637940) (depth:=4) b12_l2_k224_299.1 b12_l2_k224_301.2 (by decide)
private theorem b12_l2_k224_303 : OddCensus 17538019647970835018444217992595396235871190515712 7005847569483256872844633936767419318718895830 ∧ GridScore 10000000 17538019647970835018444217992595396235871190515712 37704335 :=
  check_grid_node (m:=161) (d:=101) (Q:=3) (c:=967792470243388186364093057625595178435398240) (depth:=4) b12_l2_k224_300.1 b12_l2_k224_302.2 (by decide)
private theorem b12_l2_k224_304 : OddCensus 23384026197294446691258957323460528314494920687616 9377566392628717878778193739987447674390724572 ∧ GridScore 10000000 23384026197294446691258957323460528314494920687616 37705672 :=
  check_grid_node (m:=159) (d:=100) (Q:=16) (c:=227671675841418183593416301599810045858637940) (depth:=4) b12_l2_k224_301.1 b12_l2_k224_303.2 (by decide)
private theorem b12_l2_k224_305 : OddCensus 35076039295941670036888435985190792471742381031424 14004626175307692869791059533179006715477395976 ∧ GridScore 10000000 35076039295941670036888435985190792471742381031424 37707669 :=
  check_grid_node (m:=161) (d:=101) (Q:=6) (c:=967792470243388186364093057625595178435398240) (depth:=4) b12_l2_k224_302.1 b12_l2_k224_304.2 (by decide)
private theorem b12_l2_k224_306 : OddCensus 46768052394588893382517914646921056628989841375232 18566144296735727910101981322231904994643289058 ∧ GridScore 10000000 46768052394588893382517914646921056628989841375232 37708993 :=
  check_grid_node (m:=159) (d:=100) (Q:=32) (c:=227671675841418183593416301599810045858637940) (depth:=4) b12_l2_k224_303.1 b12_l2_k224_305.2 (by decide)
private theorem b12_l2_k224_307 : OddCensus 70152078591883340073776871970381584943484762062848 26315839147831482029300237919600880768606556664 ∧ GridScore 10000000 70152078591883340073776871970381584943484762062848 37710869 :=
  check_grid_node (m:=163) (d:=102) (Q:=3) (c:=4107285112382981107221189533857516278007895520) (depth:=4) b12_l2_k224_303.1 b12_l2_k224_306.2 (by decide)
private theorem b12_l2_k224_308 : OddCensus 93536104789177786765035829293842113257979682750464 36599751596755704442612238513859592354784164558 ∧ GridScore 10000000 93536104789177786765035829293842113257979682750464 37712174 :=
  check_grid_node (m:=159) (d:=100) (Q:=64) (c:=227671675841418183593416301599810045858637940) (depth:=4) b12_l2_k224_305.1 b12_l2_k224_307.2 (by decide)
private theorem b12_l2_k224_309 : OddCensus 140304157183766680147553743940763169886969524125696 48941992428046957246598768876482834591788725772 ∧ GridScore 10000000 140304157183766680147553743940763169886969524125696 37713919 :=
  check_grid_node (m:=164) (d:=103) (Q:=3) (c:=6539754936221445646449272655850802617410629760) (depth:=4) b12_l2_k224_306.1 b12_l2_k224_308.2 (by decide)
private theorem b12_l2_k224_310 : OddCensus 187072209578355573530071658587684226515959365500928 71506089990727505174942595880962052047220093828 ∧ GridScore 10000000 187072209578355573530071658587684226515959365500928 37715194 :=
  check_grid_node (m:=159) (d:=100) (Q:=128) (c:=227671675841418183593416301599810045858637940) (depth:=4) b12_l2_k224_307.1 b12_l2_k224_309.2 (by decide)
private theorem b12_l2_k224_311 : OddCensus 280608314367533360295107487881526339773939048251392 96570747620735626338540425972867681471563490180 ∧ GridScore 10000000 280608314367533360295107487881526339773939048251392 37716915 :=
  check_grid_node (m:=165) (d:=104) (Q:=3) (c:=10375572735351332035232019117455600306468787600) (depth:=4) b12_l2_k224_309.1 b12_l2_k224_310.2 (by decide)
private theorem b12_l2_k224_312 : OddCensus 374144419156711147060143317175368453031918731001856 138797026080782073036189969008956791436473782226 ∧ GridScore 10000000 374144419156711147060143317175368453031918731001856 37718152 :=
  check_grid_node (m:=159) (d:=100) (Q:=256) (c:=227671675841418183593416301599810045858637940) (depth:=4) b12_l2_k224_309.1 b12_l2_k224_311.2 (by decide)
private theorem b12_l2_k224_313 : OddCensus 561216628735066720590214975763052679547878096502784 179134359699361397239023489546114148865688378204 ∧ GridScore 10000000 561216628735066720590214975763052679547878096502784 37719748 :=
  check_grid_node (m:=166) (d:=104) (Q:=3) (c:=27779759259166469642717986669316607272158366800) (depth:=4) b12_l2_k224_309.1 b12_l2_k224_312.2 (by decide)
private theorem b12_l2_k224_314 : OddCensus 748288838313422294120286634350736906063837462003712 263637912342947387689272757521247794255863392107 ∧ GridScore 10000000 748288838313422294120286634350736906063837462003712 37720923 :=
  check_grid_node (m:=164) (d:=103) (Q:=16) (c:=6539754936221445646449272655850802617410629760) (depth:=4) b12_l2_k224_311.1 b12_l2_k224_313.2 (by decide)
private theorem b12_l2_k224_315 : OddCensus 1122433257470133441180429951526105359095756193005568 356955482163364506323389867312130310019362795044 ∧ GridScore 10000000 1122433257470133441180429951526105359095756193005568 37722514 :=
  check_grid_node (m:=166) (d:=104) (Q:=6) (c:=27779759259166469642717986669316607272158366800) (depth:=4) b12_l2_k224_311.1 b12_l2_k224_314.2 (by decide)
private theorem b12_l2_k224_316 : OddCensus 1496577676626844588240573268701473812127674924007424 486081502988136867355215686235393394191699145320 ∧ GridScore 10000000 1496577676626844588240573268701473812127674924007424 37723597 :=
  check_grid_node (m:=167) (d:=105) (Q:=4) (c:=44183045678864766003180035940722603947147116720) (depth:=4) b12_l2_k224_313.1 b12_l2_k224_315.2 (by decide)
private theorem b12_l2_k224_317 : OddCensus 2244866514940266882360859903052210718191512386011136 699903828784619157208722372224639405961286987932 ∧ GridScore 10000000 2244866514940266882360859903052210718191512386011136 37725156 :=
  check_grid_node (m:=166) (d:=104) (Q:=12) (c:=27779759259166469642717986669316607272158366800) (depth:=4) b12_l2_k224_313.1 b12_l2_k224_316.2 (by decide)
private theorem b12_l2_k224_318 : OddCensus 2993155353253689176481146537402947624255349848014848 970849768740915446555774260690688800671384329276 ∧ GridScore 10000000 2993155353253689176481146537402947624255349848014848 37726238 :=
  check_grid_node (m:=167) (d:=105) (Q:=8) (c:=44183045678864766003180035940722603947147116720) (depth:=4) b12_l2_k224_315.1 b12_l2_k224_317.2 (by decide)
private theorem b12_l2_k224_319 : OddCensus 4489733029880533764721719806104421436383024772022272 1363778191832221257478426685987156343189075293640 ∧ GridScore 10000000 4489733029880533764721719806104421436383024772022272 37727757 :=
  check_grid_node (m:=169) (d:=106) (Q:=3) (c:=187847414332783533447482416955525033133782710080) (depth:=4) b12_l2_k224_316.1 b12_l2_k224_318.2 (by decide)
private theorem b12_l2_k224_320 : OddCensus 5986310706507378352962293074805895248510699696029696 1825376687510129214301427093418663305489993134024 ∧ GridScore 10000000 5986310706507378352962293074805895248510699696029696 37728774 :=
  check_grid_node (m:=167) (d:=105) (Q:=16) (c:=44183045678864766003180035940722603947147116720) (depth:=4) b12_l2_k224_317.1 b12_l2_k224_319.2 (by decide)
private theorem b12_l2_k224_321 : OddCensus 8979466059761067529443439612208842872766049544044544 2726243146429084226802196260194214698666136625916 ∧ GridScore 10000000 8979466059761067529443439612208842872766049544044544 37730293 :=
  check_grid_node (m:=169) (d:=106) (Q:=6) (c:=187847414332783533447482416955525033133782710080) (depth:=4) b12_l2_k224_318.1 b12_l2_k224_320.2 (by decide)
private theorem b12_l2_k224_322 : OddCensus 11972621413014756705924586149611790497021399392059392 3614723909283241371663836128375204142246487585824 ∧ GridScore 10000000 11972621413014756705924586149611790497021399392059392 37731300 :=
  check_grid_node (m:=167) (d:=105) (Q:=32) (c:=44183045678864766003180035940722603947147116720) (depth:=4) b12_l2_k224_319.1 b12_l2_k224_321.2 (by decide)
private theorem b12_l2_k224_323 : OddCensus 17958932119522135058886879224417685745532099088089088 5122256358601995505826134969567399497177021852300 ∧ GridScore 10000000 17958932119522135058886879224417685745532099088089088 37732727 :=
  check_grid_node (m:=171) (d:=107) (Q:=3) (c:=797418857280084304514940692303900805081638928450) (depth:=4) b12_l2_k224_319.1 b12_l2_k224_322.2 (by decide)
private theorem b12_l2_k224_324 : OddCensus 23945242826029513411849172299223580994042798784118784 7125818866901532631800951079407217215005624287912 ∧ GridScore 10000000 23945242826029513411849172299223580994042798784118784 37733719 :=
  check_grid_node (m:=167) (d:=105) (Q:=64) (c:=44183045678864766003180035940722603947147116720) (depth:=4) b12_l2_k224_321.1 b12_l2_k224_323.2 (by decide)
private theorem b12_l2_k224_325 : OddCensus 35917864239044270117773758448835371491064198176178176 9531185672709768509054650501371229054660100541178 ∧ GridScore 10000000 35917864239044270117773758448835371491064198176178176 37735046 :=
  check_grid_node (m:=172) (d:=108) (Q:=3) (c:=1269963365297912040523794435891397578463350886050) (depth:=4) b12_l2_k224_322.1 b12_l2_k224_324.2 (by decide)
private theorem b12_l2_k224_326 : OddCensus 47890485652059026823698344598447161988085597568237568 13921407799546892315823644607993404529855997176292 ∧ GridScore 10000000 47890485652059026823698344598447161988085597568237568 37736015 :=
  check_grid_node (m:=167) (d:=105) (Q:=128) (c:=44183045678864766003180035940722603947147116720) (depth:=4) b12_l2_k224_323.1 b12_l2_k224_325.2 (by decide)
private theorem b12_l2_k224_327 : OddCensus 71835728478088540235547516897670742982128396352356352 18815842732396454071279121643562831898658719609918 ∧ GridScore 10000000 71835728478088540235547516897670742982128396352356352 37737325 :=
  check_grid_node (m:=173) (d:=109) (Q:=3) (c:=2015629928408612688170793003754236523616144066850) (depth:=4) b12_l2_k224_325.1 b12_l2_k224_326.2 (by decide)
private theorem b12_l2_k224_328 : OddCensus 95780971304118053647396689196894323976171195136475136 27027172840169970305677605712660146038242714266790 ∧ GridScore 10000000 95780971304118053647396689196894323976171195136475136 37738266 :=
  check_grid_node (m:=167) (d:=105) (Q:=256) (c:=44183045678864766003180035940722603947147116720) (depth:=4) b12_l2_k224_325.1 b12_l2_k224_327.2 (by decide)
private theorem b12_l2_k224_329 : OddCensus 143671456956177080471095033795341485964256792704712704 34884797711108143157515694028889064449639315790104 ∧ GridScore 10000000 143671456956177080471095033795341485964256792704712704 37739481 :=
  check_grid_node (m:=174) (d:=109) (Q:=3) (c:=5395686269893824734487968963895956232449370271260) (depth:=4) b12_l2_k224_325.1 b12_l2_k224_328.2 (by decide)
private theorem b12_l2_k224_330 : OddCensus 191561942608236107294793378393788647952342390272950272 51356382431242353326928600695040968916933590864365 ∧ GridScore 10000000 191561942608236107294793378393788647952342390272950272 37740375 :=
  check_grid_node (m:=172) (d:=108) (Q:=16) (c:=1269963365297912040523794435891397578463350886050) (depth:=4) b12_l2_k224_327.1 b12_l2_k224_329.2 (by decide)
private theorem b12_l2_k224_331 : OddCensus 287342913912354160942190067590682971928513585409425408 66905897918323356094228087019737603480581204020722 ∧ GridScore 10000000 287342913912354160942190067590682971928513585409425408 37741540 :=
  check_grid_node (m:=175) (d:=110) (Q:=3) (c:=8584046338467448441230859715289021278896725431550) (depth:=4) b12_l2_k224_328.1 b12_l2_k224_330.2 (by decide)
private theorem b12_l2_k224_332 : OddCensus 383123885216472214589586756787577295904684780545900544 94702885328338221840341415989505250613147050421002 ∧ GridScore 10000000 383123885216472214589586756787577295904684780545900544 37742364 :=
  check_grid_node (m:=175) (d:=110) (Q:=4) (c:=8584046338467448441230859715289021278896725431550) (depth:=4) b12_l2_k224_329.1 b12_l2_k224_331.2 (by decide)
private theorem b12_l2_k224_333 : OddCensus 574685827824708321884380135181365943857027170818850816 129440501941852369040332501835486609462164597411942 ∧ GridScore 10000000 574685827824708321884380135181365943857027170818850816 37743491 :=
  check_grid_node (m:=176) (d:=111) (Q:=3) (c:=13610740140272711041951633422440249955728141224800) (depth:=4) b12_l2_k224_331.1 b12_l2_k224_332.2 (by decide)
private theorem b12_l2_k224_334 : OddCensus 766247770432944429179173513575154591809369561091801088 186542073152783513459879530940969975807596673282518 ∧ GridScore 10000000 766247770432944429179173513575154591809369561091801088 37744303 :=
  check_grid_node (m:=175) (d:=110) (Q:=8) (c:=8584046338467448441230859715289021278896725431550) (depth:=4) b12_l2_k224_331.1 b12_l2_k224_333.2 (by decide)
private theorem b12_l2_k224_335 : OddCensus 1149371655649416643768760270362731887714054341637701632 237915561218915749566291085751993439474117257692922 ∧ GridScore 10000000 1149371655649416643768760270362731887714054341637701632 37745338 :=
  check_grid_node (m:=177) (d:=111) (Q:=3) (c:=36501530376185906885233925996544306699452742375600) (depth:=4) b12_l2_k224_331.1 b12_l2_k224_334.2 (by decide)
private theorem b12_l2_k224_336 : OddCensus 1532495540865888858358347027150309183618739122183602176 348773489871695990877360149024412625395026291058568 ∧ GridScore 10000000 1532495540865888858358347027150309183618739122183602176 37746097 :=
  check_grid_node (m:=175) (d:=110) (Q:=16) (c:=8584046338467448441230859715289021278896725431550) (depth:=4) b12_l2_k224_333.1 b12_l2_k224_335.2 (by decide)
private theorem b12_l2_k224_337 : OddCensus 2298743311298833287537520540725463775428108683275403264 471459828543037155984458499299998281449236704756342 ∧ GridScore 10000000 2298743311298833287537520540725463775428108683275403264 37747123 :=
  check_grid_node (m:=177) (d:=111) (Q:=6) (c:=36501530376185906885233925996544306699452742375600) (depth:=4) b12_l2_k224_333.1 b12_l2_k224_336.2 (by decide)
private theorem b12_l2_k224_338 : OddCensus 3064991081731777716716694054300618367237478244367204352 641074274072169437227568658137311021192921870504802 ∧ GridScore 10000000 3064991081731777716716694054300618367237478244367204352 37747821 :=
  check_grid_node (m:=178) (d:=112) (Q:=4) (c:=58011360776438316299746775244507916004487394132650) (depth:=4) b12_l2_k224_335.1 b12_l2_k224_337.2 (by decide)
private theorem b12_l2_k224_339 : OddCensus 4597486622597666575075041081450927550856217366550806528 921954214421285323454543080681016783448261472381722 ∧ GridScore 10000000 4597486622597666575075041081450927550856217366550806528 37748824 :=
  check_grid_node (m:=177) (d:=111) (Q:=12) (c:=36501530376185906885233925996544306699452742375600) (depth:=4) b12_l2_k224_335.1 b12_l2_k224_338.2 (by decide)
private theorem b12_l2_k224_340 : OddCensus 6129982163463555433433388108601236734474956488734408704 1277777254249544531307013644070633444886845930380102 ∧ GridScore 10000000 6129982163463555433433388108601236734474956488734408704 37749519 :=
  check_grid_node (m:=178) (d:=112) (Q:=8) (c:=58011360776438316299746775244507916004487394132650) (depth:=4) b12_l2_k224_337.1 b12_l2_k224_339.2 (by decide)
private theorem b12_l2_k224_341 : OddCensus 9194973245195333150150082162901855101712434733101613056 1794414736024427659634487169355523860987411192801102 ∧ GridScore 10000000 9194973245195333150150082162901855101712434733101613056 37750495 :=
  check_grid_node (m:=180) (d:=113) (Q:=3) (c:=246879678274579652777419244271304326200579030373000) (depth:=4) b12_l2_k224_338.1 b12_l2_k224_340.2 (by decide)
private theorem b12_l2_k224_342 : OddCensus 12259964326927110866866776217202473468949912977468817408 2400202828216548844879227512760514583083878386025282 ∧ GridScore 10000000 12259964326927110866866776217202473468949912977468817408 37751148 :=
  check_grid_node (m:=178) (d:=112) (Q:=16) (c:=58011360776438316299746775244507916004487394132650) (depth:=4) b12_l2_k224_339.1 b12_l2_k224_341.2 (by decide)
private theorem b12_l2_k224_343 : OddCensus 18389946490390666300300164325803710203424869466203226112 3584458178154060976120850666507059124475824574972702 ∧ GridScore 10000000 18389946490390666300300164325803710203424869466203226112 37752123 :=
  check_grid_node (m:=180) (d:=113) (Q:=6) (c:=246879678274579652777419244271304326200579030373000) (depth:=4) b12_l2_k224_340.1 b12_l2_k224_342.2 (by decide)
private theorem b12_l2_k224_344 : OddCensus 24519928653854221733733552434404946937899825954937634816 4750911963614954702483856033514519460258645020088222 ∧ GridScore 10000000 24519928653854221733733552434404946937899825954937634816 37752769 :=
  check_grid_node (m:=178) (d:=112) (Q:=32) (c:=58011360776438316299746775244507916004487394132650) (depth:=4) b12_l2_k224_341.1 b12_l2_k224_343.2 (by decide)
private theorem b12_l2_k224_345 : OddCensus 36779892980781332600600328651607420406849738932406452224 6735952786928833176762980119805924100979723355473202 ∧ GridScore 10000000 36779892980781332600600328651607420406849738932406452224 37753685 :=
  check_grid_node (m:=182) (d:=114) (Q:=3) (c:=1049111243772085000231391220947537037370933232526750) (depth:=4) b12_l2_k224_341.1 b12_l2_k224_344.2 (by decide)
private theorem b12_l2_k224_346 : OddCensus 49039857307708443467467104868809893875799651909875269632 9363066395717363832599162537363277795778690691942982 ∧ GridScore 10000000 49039857307708443467467104868809893875799651909875269632 37754322 :=
  check_grid_node (m:=178) (d:=112) (Q:=64) (c:=58011360776438316299746775244507916004487394132650) (depth:=4) b12_l2_k224_343.1 b12_l2_k224_345.2 (by decide)
private theorem b12_l2_k224_347 : OddCensus 73559785961562665201200657303214840813699477864812904448 12528650130160417188332890140006582115368745922872750 ∧ GridScore 10000000 73559785961562665201200657303214840813699477864812904448 37755174 :=
  check_grid_node (m:=183) (d:=115) (Q:=3) (c:=1669455283567752652542126899420863285555485056977350) (depth:=4) b12_l2_k224_344.1 b12_l2_k224_346.2 (by decide)
private theorem b12_l2_k224_348 : OddCensus 98079714615416886934934209737619787751599303819750539264 18293169222055438889719603861518361443585455589413762 ∧ GridScore 10000000 98079714615416886934934209737619787751599303819750539264 37755796 :=
  check_grid_node (m:=178) (d:=112) (Q:=128) (c:=58011360776438316299746775244507916004487394132650) (depth:=4) b12_l2_k224_345.1 b12_l2_k224_347.2 (by decide)
private theorem b12_l2_k224_349 : OddCensus 147119571923125330402401314606429681627398955729625808896 24734688362355882629039524167096601153989309718293764 ∧ GridScore 10000000 147119571923125330402401314606429681627398955729625808896 37756637 :=
  check_grid_node (m:=184) (d:=116) (Q:=3) (c:=2648101484279883517825442668046886590881114228308900) (depth:=4) b12_l2_k224_347.1 b12_l2_k224_348.2 (by decide)
private theorem b12_l2_k224_350 : OddCensus 196159429230833773869868419475239575503198607639501078528 35508696762795877385025711765969684273340608853149910 ∧ GridScore 10000000 196159429230833773869868419475239575503198607639501078528 37757241 :=
  check_grid_node (m:=178) (d:=112) (Q:=256) (c:=58011360776438316299746775244507916004487394132650) (depth:=4) b12_l2_k224_347.1 b12_l2_k224_349.2 (by decide)
private theorem b12_l2_k224_351 : OddCensus 294239143846250660804802629212859363254797911459251617792 45874919259187563234233778297421176120630849455027858 ∧ GridScore 10000000 294239143846250660804802629212859363254797911459251617792 37758021 :=
  check_grid_node (m:=185) (d:=116) (Q:=3) (c:=7099982240460557257937781066502522019029074380248500) (depth:=4) b12_l2_k224_347.1 b12_l2_k224_350.2 (by decide)
private theorem b12_l2_k224_352 : OddCensus 392318858461667547739736838950479151006397215279002157056 67512248278355926301209211752802945757094864683608668 ∧ GridScore 10000000 392318858461667547739736838950479151006397215279002157056 37758595 :=
  check_grid_node (m:=183) (d:=115) (Q:=16) (c:=1669455283567752652542126899420863285555485056977350) (depth:=4) b12_l2_k224_349.1 b12_l2_k224_351.2 (by decide)
private theorem b12_l2_k224_353 : OddCensus 588478287692501321609605258425718726509595822918503235584 91427226620410174720841300481925789164513516782603980 ∧ GridScore 10000000 588478287692501321609605258425718726509595822918503235584 37759372 :=
  check_grid_node (m:=185) (d:=116) (Q:=6) (c:=7099982240460557257937781066502522019029074380248500) (depth:=4) b12_l2_k224_349.1 b12_l2_k224_352.2 (by decide)
private theorem b12_l2_k224_354 : OddCensus 784637716923335095479473677900958302012794430558004314112 124543612226666766921186230293593784351963899531871223 ∧ GridScore 10000000 784637716923335095479473677900958302012794430558004314112 37759902 :=
  check_grid_node (m:=186) (d:=117) (Q:=4) (c:=11287151254065501281849805798029650389225707989113000) (depth:=4) b12_l2_k224_351.1 b12_l2_k224_353.2 (by decide)
private theorem b12_l2_k224_355 : OddCensus 1176956575385002643219210516851437453019191645837006471168 179259995775296147417837330927079552141679263583648290 ∧ GridScore 10000000 1176956575385002643219210516851437453019191645837006471168 37760664 :=
  check_grid_node (m:=185) (d:=116) (Q:=12) (c:=7099982240460557257937781066502522019029074380248500) (depth:=4) b12_l2_k224_351.1 b12_l2_k224_354.2 (by decide)
private theorem b12_l2_k224_356 : OddCensus 1569275433846670190958947355801916604025588861116008628224 248764612555368582094746204474271005627179616936290710 ∧ GridScore 10000000 1569275433846670190958947355801916604025588861116008628224 37761193 :=
  check_grid_node (m:=186) (d:=117) (Q:=8) (c:=11287151254065501281849805798029650389225707989113000) (depth:=4) b12_l2_k224_353.1 b12_l2_k224_355.2 (by decide)
private theorem b12_l2_k224_357 : OddCensus 2353913150770005286438421033702874906038383291674012942336 349545598687007467190790206062217743176230092175480817 ∧ GridScore 10000000 2353913150770005286438421033702874906038383291674012942336 37761936 :=
  check_grid_node (m:=188) (d:=118) (Q:=3) (c:=48040083473114620225752030585415301341842492743977800) (depth:=4) b12_l2_k224_354.1 b12_l2_k224_356.2 (by decide)
private theorem b12_l2_k224_358 : OddCensus 3138550867693340381917894711603833208051177722232017256448 467711869989386560936662988246379115656567113865407295 ∧ GridScore 10000000 3138550867693340381917894711603833208051177722232017256448 37762433 :=
  check_grid_node (m:=186) (d:=117) (Q:=16) (c:=11287151254065501281849805798029650389225707989113000) (depth:=4) b12_l2_k224_355.1 b12_l2_k224_357.2 (by decide)
private theorem b12_l2_k224_359 : OddCensus 4707826301540010572876842067405749812076766583348025884672 698768585476049982633954156011518923275712002223509898 ∧ GridScore 10000000 4707826301540010572876842067405749812076766583348025884672 37763176 :=
  check_grid_node (m:=188) (d:=118) (Q:=6) (c:=48040083473114620225752030585415301341842492743977800) (depth:=4) b12_l2_k224_356.1 b12_l2_k224_358.2 (by decide)
private theorem b12_l2_k224_360 : OddCensus 6277101735386680763835789423207666416102355444464034512896 926449347115188294228441520700816870206005792738998827 ∧ GridScore 10000000 6277101735386680763835789423207666416102355444464034512896 37763668 :=
  check_grid_node (m:=186) (d:=117) (Q:=32) (c:=11287151254065501281849805798029650389225707989113000) (depth:=4) b12_l2_k224_357.1 b12_l2_k224_359.2 (by decide)
private theorem b12_l2_k224_361 : OddCensus 9415652603080021145753684134811499624153533166696051769344 1313426287604495599333426463147758721175147089565931017 ∧ GridScore 10000000 9415652603080021145753684134811499624153533166696051769344 37764366 :=
  check_grid_node (m:=190) (d:=119) (Q:=3) (c:=204180305068001658457421637865103973391592367669102000) (depth:=4) b12_l2_k224_357.1 b12_l2_k224_360.2 (by decide)
private theorem b12_l2_k224_362 : OddCensus 12554203470773361527671578846415332832204710888928069025792 1826353184676585235480272634623326307924819053324931463 ∧ GridScore 10000000 12554203470773361527671578846415332832204710888928069025792 37764851 :=
  check_grid_node (m:=186) (d:=117) (Q:=64) (c:=11287151254065501281849805798029650389225707989113000) (depth:=4) b12_l2_k224_359.1 b12_l2_k224_361.2 (by decide)
private theorem b12_l2_k224_363 : OddCensus 18831305206160042291507368269622999248307066333392103538688 2444485813450328212381233301860292527224177339672400493 ∧ GridScore 10000000 18831305206160042291507368269622999248307066333392103538688 37765501 :=
  check_grid_node (m:=191) (d:=120) (Q:=3) (c:=324986985566569306378062773601957157648284518539987350) (depth:=4) b12_l2_k224_360.1 b12_l2_k224_362.2 (by decide)
private theorem b12_l2_k224_364 : OddCensus 25108406941546723055343157692830665664409421777856138051584 3568595486005566105026063420371373490473361191768774147 ∧ GridScore 10000000 25108406941546723055343157692830665664409421777856138051584 37765975 :=
  check_grid_node (m:=186) (d:=117) (Q:=128) (c:=11287151254065501281849805798029650389225707989113000) (depth:=4) b12_l2_k224_361.1 b12_l2_k224_363.2 (by decide)
private theorem b12_l2_k224_365 : OddCensus 37662610412320084583014736539245998496614132666784207077376 4828560244258548938065223610875312771192662978058995695 ∧ GridScore 10000000 37662610412320084583014736539245998496614132666784207077376 37766617 :=
  check_grid_node (m:=192) (d:=121) (Q:=3) (c:=515681828337035593591636797781617969160914277352707200) (depth:=4) b12_l2_k224_363.1 b12_l2_k224_364.2 (by decide)
private theorem b12_l2_k224_366 : OddCensus 50216813883093446110686315385661331328818843555712276103168 6928601312596642822537523065642131196410161194052472298 ∧ GridScore 10000000 50216813883093446110686315385661331328818843555712276103168 37767077 :=
  check_grid_node (m:=186) (d:=117) (Q:=256) (c:=11287151254065501281849805798029650389225707989113000) (depth:=4) b12_l2_k224_363.1 b12_l2_k224_365.2 (by decide)
private theorem b12_l2_k224_367 : OddCensus 75325220824640169166029473078491996993228265333568414154752 8951730455262825707039706930503307015218546617085399833 ∧ GridScore 10000000 75325220824640169166029473078491996993228265333568414154752 37767672 :=
  check_grid_node (m:=193) (d:=121) (Q:=3) (c:=1382313789847887077266470860720170389556339660126006800) (depth:=4) b12_l2_k224_363.1 b12_l2_k224_366.2 (by decide)
private theorem b12_l2_k224_368 : OddCensus 100433627766186892221372630771322662657637687111424552206336 13177760809101818487905578407252428884792606486192704858 ∧ GridScore 10000000 100433627766186892221372630771322662657637687111424552206336 37768110 :=
  check_grid_node (m:=191) (d:=120) (Q:=16) (c:=324986985566569306378062773601957157648284518539987350) (depth:=4) b12_l2_k224_365.1 b12_l2_k224_367.2 (by decide)
private theorem b12_l2_k224_369 : OddCensus 150650441649280338332058946156983993986456530667136828309504 17169483807860589873730099810704020846478996907927388422 ∧ GridScore 10000000 150650441649280338332058946156983993986456530667136828309504 37768680 :=
  check_grid_node (m:=194) (d:=122) (Q:=3) (c:=2198105534676148303194224155571418488310900771020043600) (depth:=4) b12_l2_k224_366.1 b12_l2_k224_368.2 (by decide)
private theorem b12_l2_k224_370 : OddCensus 200867255532373784442745261542645325315275374222849104412672 24313054198158746283828572048096141490321800187897774019 ∧ GridScore 10000000 200867255532373784442745261542645325315275374222849104412672 37769084 :=
  check_grid_node (m:=194) (d:=122) (Q:=4) (c:=2198105534676148303194224155571418488310900771020043600) (depth:=4) b12_l2_k224_367.1 b12_l2_k224_369.2 (by decide)
private theorem b12_l2_k224_371 : OddCensus 301300883298560676664117892313967987972913061334273656619008 33241710320899147147624566193915309421387294875119224038 ∧ GridScore 10000000 301300883298560676664117892313967987972913061334273656619008 37769636 :=
  check_grid_node (m:=195) (d:=123) (Q:=3) (c:=3484801457413405846527428539320541505858745124787874000) (depth:=4) b12_l2_k224_369.1 b12_l2_k224_370.2 (by decide)
private theorem b12_l2_k224_372 : OddCensus 401734511064747568885490523085290650630550748445698208825344 47892131293652431027307830045889689796685504049552136794 ∧ GridScore 10000000 401734511064747568885490523085290650630550748445698208825344 37770034 :=
  check_grid_node (m:=194) (d:=122) (Q:=8) (c:=2198105534676148303194224155571418488310900771020043600) (depth:=4) b12_l2_k224_369.1 b12_l2_k224_371.2 (by decide)
private theorem b12_l2_k224_373 : OddCensus 602601766597121353328235784627935975945826122668547313238016 61095654669400279864417835416696747904652205948194581908 ∧ GridScore 10000000 602601766597121353328235784627935975945826122668547313238016 37770541 :=
  check_grid_node (m:=196) (d:=123) (Q:=3) (c:=9356453228123665012594191694614056645867315677512648000) (depth:=4) b12_l2_k224_369.1 b12_l2_k224_372.2 (by decide)
private theorem b12_l2_k224_374 : OddCensus 803469022129495137770981046170581301261101496891396417650688 89566564044850855929183738291755702496765891301431262720 ∧ GridScore 10000000 803469022129495137770981046170581301261101496891396417650688 37770913 :=
  check_grid_node (m:=194) (d:=122) (Q:=16) (c:=2198105534676148303194224155571418488310900771020043600) (depth:=4) b12_l2_k224_371.1 b12_l2_k224_373.2 (by decide)
private theorem b12_l2_k224_375 : OddCensus 1205203533194242706656471569255871951891652245337094626476032 121094052043978527129000037405900763537733712955653611010 ∧ GridScore 10000000 1205203533194242706656471569255871951891652245337094626476032 37771416 :=
  check_grid_node (m:=196) (d:=123) (Q:=6) (c:=9356453228123665012594191694614056645867315677512648000) (depth:=4) b12_l2_k224_371.1 b12_l2_k224_374.2 (by decide)
private theorem b12_l2_k224_376 : OddCensus 1606938044258990275541962092341162602522202993782792835301376 164716124570512199515642692039000635312083058097956348116 ∧ GridScore 10000000 1606938044258990275541962092341162602522202993782792835301376 37771758 :=
  check_grid_node (m:=197) (d:=124) (Q:=4) (c:=14864687789841629092589159385798138380934364423145094000) (depth:=4) b12_l2_k224_373.1 b12_l2_k224_375.2 (by decide)
private theorem b12_l2_k224_377 : OddCensus 2410407066388485413312943138511743903783304490674189252952064 236800338115559039827168777840667656137345042109263355852 ∧ GridScore 10000000 2410407066388485413312943138511743903783304490674189252952064 37772250 :=
  check_grid_node (m:=196) (d:=123) (Q:=12) (c:=9356453228123665012594191694614056645867315677512648000) (depth:=4) b12_l2_k224_373.1 b12_l2_k224_376.2 (by decide)
private theorem b12_l2_k224_378 : OddCensus 3213876088517980551083924184682325205044405987565585670602752 328334991846202366431449750650508538352595417255177143426 ∧ GridScore 10000000 3213876088517980551083924184682325205044405987565585670602752 37772591 :=
  check_grid_node (m:=197) (d:=124) (Q:=8) (c:=14864687789841629092589159385798138380934364423145094000) (depth:=4) b12_l2_k224_375.1 b12_l2_k224_377.2 (by decide)
private theorem b12_l2_k224_379 : OddCensus 4820814132776970826625886277023487807566608981348378505904128 461202387460383117173043875625702847958239601162225605656 ∧ GridScore 10000000 4820814132776970826625886277023487807566608981348378505904128 37773070 :=
  check_grid_node (m:=199) (d:=125) (Q:=3) (c:=63318749004901607514183573850726297133575765081163566896) (depth:=4) b12_l2_k224_376.1 b12_l2_k224_378.2 (by decide)
private theorem b12_l2_k224_380 : OddCensus 6427752177035961102167848369364650410088811975131171341205504 616742061086302745214993252122448576631258166658389831948 ∧ GridScore 10000000 6427752177035961102167848369364650410088811975131171341205504 37773390 :=
  check_grid_node (m:=197) (d:=124) (Q:=16) (c:=14864687789841629092589159385798138380934364423145094000) (depth:=4) b12_l2_k224_377.1 b12_l2_k224_379.2 (by decide)
private theorem b12_l2_k224_381 : OddCensus 9641628265553941653251772554046975615133217962696757011808256 921307517625944201746252117823912963644908503383715658506 ∧ GridScore 10000000 9641628265553941653251772554046975615133217962696757011808256 37773868 :=
  check_grid_node (m:=199) (d:=125) (Q:=6) (c:=63318749004901607514183573850726297133575765081163566896) (depth:=4) b12_l2_k224_378.1 b12_l2_k224_380.2 (by decide)
private theorem b12_l2_k224_382 : OddCensus 12855504354071922204335696738729300820177623950262342682411008 1221085833401870527948692824189264688946065850260478557848 ∧ GridScore 10000000 12855504354071922204335696738729300820177623950262342682411008 37774185 :=
  check_grid_node (m:=197) (d:=124) (Q:=32) (c:=14864687789841629092589159385798138380934364423145094000) (depth:=4) b12_l2_k224_379.1 b12_l2_k224_381.2 (by decide)
private theorem b12_l2_k224_383 : OddCensus 19283256531107883306503545108093951230266435925393514023616512 1731911804368148538438290936160254188498365899890493796426 ∧ GridScore 10000000 19283256531107883306503545108093951230266435925393514023616512 37774635 :=
  check_grid_node (m:=201) (d:=126) (Q:=3) (c:=269355948147835409742876155428486470346004841932568824256) (depth:=4) b12_l2_k224_379.1 b12_l2_k224_382.2 (by decide)
private theorem b12_l2_k224_384 : OddCensus 25711008708143844408671393477458601640355247900524685364822016 2406534252875215050080475062743602016484750717530300974154 ∧ GridScore 10000000 25711008708143844408671393477458601640355247900524685364822016 37774947 :=
  check_grid_node (m:=197) (d:=124) (Q:=64) (c:=14864687789841629092589159385798138380934364423145094000) (depth:=4) b12_l2_k224_381.1 b12_l2_k224_383.2 (by decide)
private theorem b12_l2_k224_385 : OddCensus 38566513062215766613007090216187902460532871850787028047233024 3222068460354644802661497733651575663779314580827295555742 ∧ GridScore 10000000 38566513062215766613007090216187902460532871850787028047233024 37775365 :=
  check_grid_node (m:=202) (d:=127) (Q:=3) (c:=428424421463486242268196719657907614251125811577786633856) (depth:=4) b12_l2_k224_382.1 b12_l2_k224_384.2 (by decide)
private theorem b12_l2_k224_386 : OddCensus 51422017416287688817342786954917203280710495801049370729644032 4702365274866690235106736825999632294178050328183664427722 ∧ GridScore 10000000 51422017416287688817342786954917203280710495801049370729644032 37775670 :=
  check_grid_node (m:=197) (d:=124) (Q:=128) (c:=14864687789841629092589159385798138380934364423145094000) (depth:=4) b12_l2_k224_383.1 b12_l2_k224_385.2 (by decide)
private theorem b12_l2_k224_387 : OddCensus 77133026124431533226014180432375804921065743701574056094466048 6364618631999508206910074884138584662013473768116279361300 ∧ GridScore 10000000 77133026124431533226014180432375804921065743701574056094466048 37776083 :=
  check_grid_node (m:=203) (d:=128) (Q:=3) (c:=679454355914747712347218235082462856976394841799145989631) (depth:=4) b12_l2_k224_385.1 b12_l2_k224_386.2 (by decide)
private theorem b12_l2_k224_388 : OddCensus 102844034832575377634685573909834406561420991602098741459288064 9128435244718024222781314561122897246002873153363716229598 ∧ GridScore 10000000 102844034832575377634685573909834406561420991602098741459288064 37776379 :=
  check_grid_node (m:=197) (d:=124) (Q:=256) (c:=14864687789841629092589159385798138380934364423145094000) (depth:=4) b12_l2_k224_385.1 b12_l2_k224_387.2 (by decide)
private theorem b12_l2_k224_389 : OddCensus 154266052248863066452028360864751609842131487403148112188932096 11803230580467265515939139293551315821980586268382417746972 ∧ GridScore 10000000 154266052248863066452028360864751609842131487403148112188932096 37776762 :=
  check_grid_node (m:=204) (d:=128) (Q:=3) (c:=1823798534297480701563585788905558195041901943776655024799) (depth:=4) b12_l2_k224_385.1 b12_l2_k224_388.2 (by decide)
private theorem b12_l2_k224_390 : OddCensus 205688069665150755269371147819668813122841983204197482918576128 17370023080239766717830501886181295023596341786233772849717 ∧ GridScore 10000000 205688069665150755269371147819668813122841983204197482918576128 37777044 :=
  check_grid_node (m:=202) (d:=127) (Q:=16) (c:=428424421463486242268196719657907614251125811577786633856) (depth:=4) b12_l2_k224_387.1 b12_l2_k224_389.2 (by decide)
private theorem b12_l2_k224_391 : OddCensus 308532104497726132904056721729503219684262974806296224377864192 23526942872224749633465358003938064978416017143226523743760 ∧ GridScore 10000000 308532104497726132904056721729503219684262974806296224377864192 37777426 :=
  check_grid_node (m:=204) (d:=128) (Q:=6) (c:=1823798534297480701563585788905558195041901943776655024799) (depth:=4) b12_l2_k224_387.1 b12_l2_k224_390.2 (by decide)
private theorem b12_l2_k224_392 : OddCensus 411376139330301510538742295639337626245683966408394965837152256 32058273768982917977006616482334944930837670867956112654110 ∧ GridScore 10000000 411376139330301510538742295639337626245683966408394965837152256 37777686 :=
  check_grid_node (m:=205) (d:=129) (Q:=4) (c:=2898284492488244525740582067640615736306898437784606822355) (depth:=4) b12_l2_k224_389.1 b12_l2_k224_391.2 (by decide)
private theorem b12_l2_k224_393 : OddCensus 617064208995452265808113443459006439368525949612592448755728384 46127879060917748369049705533150276454785673018602906511892 ∧ GridScore 10000000 617064208995452265808113443459006439368525949612592448755728384 37778060 :=
  check_grid_node (m:=204) (d:=128) (Q:=12) (c:=1823798534297480701563585788905558195041901943776655024799) (depth:=4) b12_l2_k224_389.1 b12_l2_k224_392.2 (by decide)
private theorem b12_l2_k224_394 : OddCensus 822752278660603021077484591278675252491367932816789931674304512 64037029249256054555600312381505323196130186342373913558036 ∧ GridScore 10000000 822752278660603021077484591278675252491367932816789931674304512 37778320 :=
  check_grid_node (m:=205) (d:=129) (Q:=8) (c:=2898284492488244525740582067640615736306898437784606822355) (depth:=4) b12_l2_k224_391.1 b12_l2_k224_393.2 (by decide)
private theorem b12_l2_k224_395 : OddCensus 1234128417990904531616226886918012878737051899225184897511456768 90001090699277733535294646154795268740691271097254437505172 ∧ GridScore 10000000 1234128417990904531616226886918012878737051899225184897511456768 37778685 :=
  check_grid_node (m:=207) (d:=130) (Q:=3) (c:=12346518214653718588074915137695418204555320997403716695191) (depth:=4) b12_l2_k224_392.1 b12_l2_k224_394.2 (by decide)
private theorem b12_l2_k224_396 : OddCensus 1645504557321206042154969182557350504982735865633579863348609024 120396370752141807392963788558690249853928316550373121171398 ∧ GridScore 10000000 1645504557321206042154969182557350504982735865633579863348609024 37778929 :=
  check_grid_node (m:=205) (d:=129) (Q:=16) (c:=2898284492488244525740582067640615736306898437784606822355) (depth:=4) b12_l2_k224_393.1 b12_l2_k224_395.2 (by decide)
private theorem b12_l2_k224_397 : OddCensus 2468256835981809063232453773836025757474103798450369795022913536 179922663109845685672176371726425970815837386800970563260160 ∧ GridScore 10000000 2468256835981809063232453773836025757474103798450369795022913536 37779294 :=
  check_grid_node (m:=207) (d:=130) (Q:=6) (c:=12346518214653718588074915137695418204555320997403716695191) (depth:=4) b12_l2_k224_394.1 b12_l2_k224_396.2 (by decide)
private theorem b12_l2_k224_398 : OddCensus 3291009114642412084309938365114701009965471731267159726697218048 238538074081725851583122812205875215538976558160794866824184 ∧ GridScore 10000000 3291009114642412084309938365114701009965471731267159726697218048 37779536 :=
  check_grid_node (m:=205) (d:=129) (Q:=32) (c:=2898284492488244525740582067640615736306898437784606822355) (depth:=4) b12_l2_k224_395.1 b12_l2_k224_397.2 (by decide)
private theorem b12_l2_k224_399 : OddCensus 4936513671963618126464907547672051514948207596900739590045827072 338299053473174663136593383307361832926807449894034067117586 ∧ GridScore 10000000 4936513671963618126464907547672051514948207596900739590045827072 37779879 :=
  check_grid_node (m:=209) (d:=131) (Q:=3) (c:=52527680546821927428145694936963713073833324955875354489464) (depth:=4) b12_l2_k224_395.1 b12_l2_k224_398.2 (by decide)
private theorem b12_l2_k224_400 : OddCensus 6582018229284824168619876730229402019930943462534319453394436096 470244948811903370947476878098991321376122266061526856929138 ∧ GridScore 10000000 6582018229284824168619876730229402019930943462534319453394436096 37780118 :=
  check_grid_node (m:=205) (d:=129) (Q:=64) (c:=2898284492488244525740582067640615736306898437784606822355) (depth:=4) b12_l2_k224_397.1 b12_l2_k224_399.2 (by decide)
private theorem b12_l2_k224_401 : OddCensus 9873027343927236252929815095344103029896415193801479180091654144 629747359364278889424548988785648123559508226817512552010116 ∧ GridScore 10000000 9873027343927236252929815095344103029896415193801479180091654144 37780437 :=
  check_grid_node (m:=210) (d:=132) (Q:=3) (c:=83566764506307611817504514672442270799280289702528973051420) (depth:=4) b12_l2_k224_398.1 b12_l2_k224_400.2 (by decide)
private theorem b12_l2_k224_402 : OddCensus 13164036458569648337239753460458804039861886925068638906788872192 918943624877290033687194396052492534047377208415146654455542 ∧ GridScore 10000000 13164036458569648337239753460458804039861886925068638906788872192 37780670 :=
  check_grid_node (m:=205) (d:=129) (Q:=128) (c:=2898284492488244525740582067640615736306898437784606822355) (depth:=4) b12_l2_k224_399.1 b12_l2_k224_401.2 (by decide)
private theorem b12_l2_k224_403 : OddCensus 19746054687854472505859630190688206059792830387602958360183308288 1244538126952030745599121446437850021430709285532660197912974 ∧ GridScore 10000000 19746054687854472505859630190688206059792830387602958360183308288 37780986 :=
  check_grid_node (m:=211) (d:=133) (Q:=3) (c:=132575844442337639800702651096882098786828128776192581307140) (depth:=4) b12_l2_k224_401.1 b12_l2_k224_402.2 (by decide)
private theorem b12_l2_k224_404 : OddCensus 26328072917139296674479506920917608079723773850137277813577744384 1784284821109671079705395188546314982764362048993213161716982 ∧ GridScore 10000000 26328072917139296674479506920917608079723773850137277813577744384 37781212 :=
  check_grid_node (m:=205) (d:=129) (Q:=256) (c:=2898284492488244525740582067640615736306898437784606822355) (depth:=4) b12_l2_k224_401.1 b12_l2_k224_403.2 (by decide)
private theorem b12_l2_k224_405 : OddCensus 39492109375708945011719260381376412119585660775205916720366616576 2307139538119054378154564833046585766605380365616057433026624 ∧ GridScore 10000000 39492109375708945011719260381376412119585660775205916720366616576 37781505 :=
  check_grid_node (m:=212) (d:=133) (Q:=3) (c:=355773152174374425794290658639734239782374218994339585279920) (depth:=4) b12_l2_k224_401.1 b12_l2_k224_404.2 (by decide)
private theorem b12_l2_k224_406 : OddCensus 52656145834278593348959013841835216159447547700274555627155488768 3396189196006072453726965417626601015543633463144607466435600 ∧ GridScore 10000000 52656145834278593348959013841835216159447547700274555627155488768 37781720 :=
  check_grid_node (m:=210) (d:=132) (Q:=16) (c:=83566764506307611817504514672442270799280289702528973051420) (depth:=4) b12_l2_k224_403.1 b12_l2_k224_405.2 (by decide)
private theorem b12_l2_k224_407 : OddCensus 78984218751417890023438520762752824239171321550411833440733233152 4425337265657884672708316453596789199352687742815344486454692 ∧ GridScore 10000000 78984218751417890023438520762752824239171321550411833440733233152 37782001 :=
  check_grid_node (m:=213) (d:=134) (Q:=3) (c:=565520010545833975329730673807935769206311258550703967646440) (depth:=4) b12_l2_k224_404.1 b12_l2_k224_406.2 (by decide)
private theorem b12_l2_k224_408 : OddCensus 105312291668557186697918027683670432318895095400549111254310977536 6268718204941374767658946730622297091487868906349254420133189 ∧ GridScore 10000000 105312291668557186697918027683670432318895095400549111254310977536 37782200 :=
  check_grid_node (m:=213) (d:=134) (Q:=4) (c:=565520010545833975329730673807935769206311258550703967646440) (depth:=4) b12_l2_k224_405.1 b12_l2_k224_407.2 (by decide)
private theorem b12_l2_k224_409 : OddCensus 157968437502835780046877041525505648478342643100823666881466466304 8573140775022365147663606389852797452439555472739425866478124 ∧ GridScore 10000000 157968437502835780046877041525505648478342643100823666881466466304 37782472 :=
  check_grid_node (m:=214) (d:=135) (Q:=3) (c:=896453942643025709041202697739987071186300809850745548713616) (depth:=4) b12_l2_k224_407.1 b12_l2_k224_408.2 (by decide)
private theorem b12_l2_k224_410 : OddCensus 210624583337114373395836055367340864637790190801098222508621955072 12348494599302525451717080248748211849117664824281738460667822 ∧ GridScore 10000000 210624583337114373395836055367340864637790190801098222508621955072 37782668 :=
  check_grid_node (m:=213) (d:=134) (Q:=8) (c:=565520010545833975329730673807935769206311258550703967646440) (depth:=4) b12_l2_k224_407.1 b12_l2_k224_409.2 (by decide)
private theorem b12_l2_k224_411 : OddCensus 315936875005671560093754083051011296956685286201647333762932932608 15755825568909189837087417003504592176921383705683590364666120 ∧ GridScore 10000000 315936875005671560093754083051011296956685286201647333762932932608 37782918 :=
  check_grid_node (m:=215) (d:=135) (Q:=3) (c:=2409219970853131593048232250176215253813183426473878662167843) (depth:=4) b12_l2_k224_407.1 b12_l2_k224_410.2 (by decide)
private theorem b12_l2_k224_412 : OddCensus 421249166674228746791672110734681729275580381602196445017243910144 23098929220037539909179673347630405643675346788761148152535529 ∧ GridScore 10000000 421249166674228746791672110734681729275580381602196445017243910144 37783101 :=
  check_grid_node (m:=213) (d:=134) (Q:=16) (c:=565520010545833975329730673807935769206311258550703967646440) (depth:=4) b12_l2_k224_409.1 b12_l2_k224_411.2 (by decide)
private theorem b12_l2_k224_413 : OddCensus 631873750011343120187508166102022593913370572403294667525865865216 31234117381524975476421807489668403407576947398475917622900980 ∧ GridScore 10000000 631873750011343120187508166102022593913370572403294667525865865216 37783349 :=
  check_grid_node (m:=215) (d:=135) (Q:=6) (c:=2409219970853131593048232250176215253813183426473878662167843) (depth:=4) b12_l2_k224_409.1 b12_l2_k224_412.2 (by decide)
private theorem b12_l2_k224_414 : OddCensus 842498333348457493583344221469363458551160763204392890034487820288 42497993781067346889285410834859648531118297976247287207318449 ∧ GridScore 10000000 842498333348457493583344221469363458551160763204392890034487820288 37783518 :=
  check_grid_node (m:=216) (d:=136) (Q:=4) (c:=3826408189002032530135427691456341873703291324399689639913633) (depth:=4) b12_l2_k224_411.1 b12_l2_k224_413.2 (by decide)
private theorem b12_l2_k224_415 : OddCensus 1263747500022686240375016332204045187826741144806589335051731730432 61077778781914410494603819203135804087196167557156573877511832 ∧ GridScore 10000000 1263747500022686240375016332204045187826741144806589335051731730432 37783760 :=
  check_grid_node (m:=215) (d:=135) (Q:=12) (c:=2409219970853131593048232250176215253813183426473878662167843) (depth:=4) b12_l2_k224_411.1 b12_l2_k224_414.2 (by decide)
private theorem b12_l2_k224_416 : OddCensus 1684996666696914987166688442938726917102321526408785780068975640576 84718453805841289580817795152378516115970775939603311308205638 ∧ GridScore 10000000 1684996666696914987166688442938726917102321526408785780068975640576 37783928 :=
  check_grid_node (m:=216) (d:=136) (Q:=8) (c:=3826408189002032530135427691456341873703291324399689639913633) (depth:=4) b12_l2_k224_413.1 b12_l2_k224_415.2 (by decide)
private theorem b12_l2_k224_417 : OddCensus 2527495000045372480750032664408090375653482289613178670103463460864 119025493415121856398459449096370727700263665744577512590441211 ∧ GridScore 10000000 2527495000045372480750032664408090375653482289613178670103463460864 37784164 :=
  check_grid_node (m:=218) (d:=137) (Q:=3) (c:=16311801909428688012128191616836416029323952364787935307358234) (depth:=4) b12_l2_k224_414.1 b12_l2_k224_416.2 (by decide)
private theorem b12_l2_k224_418 : OddCensus 3369993333393829974333376885877453834204643052817571560137951281152 159132395559827653019329796584771010719251519882556795633903705 ∧ GridScore 10000000 3369993333393829974333376885877453834204643052817571560137951281152 37784322 :=
  check_grid_node (m:=216) (d:=136) (Q:=16) (c:=3826408189002032530135427691456341873703291324399689639913633) (depth:=4) b12_l2_k224_415.1 b12_l2_k224_417.2 (by decide)
private theorem b12_l2_k224_419 : OddCensus 5054990000090744961500065328816180751306964579226357340206926921728 237773453073950308599165871675400674454261511476263762074451162 ∧ GridScore 10000000 5054990000090744961500065328816180751306964579226357340206926921728 37784558 :=
  check_grid_node (m:=218) (d:=137) (Q:=6) (c:=16311801909428688012128191616836416029323952364787935307358234) (depth:=4) b12_l2_k224_416.1 b12_l2_k224_418.2 (by decide)
private theorem b12_l2_k224_420 : OddCensus 6739986666787659948666753771754907668409286105635143120275902562304 315134726970948341447911403859641140964374370395377956103224957 ∧ GridScore 10000000 6739986666787659948666753771754907668409286105635143120275902562304 37784714 :=
  check_grid_node (m:=216) (d:=136) (Q:=32) (c:=3826408189002032530135427691456341873703291324399689639913633) (depth:=4) b12_l2_k224_417.1 b12_l2_k224_419.2 (by decide)
private theorem b12_l2_k224_421 : OddCensus 10109980000181489923000130657632361502613929158452714680413853843456 447098803721188653098528268195701682390620090086858260351381185 ∧ GridScore 10000000 10109980000181489923000130657632361502613929158452714680413853843456 37784936 :=
  check_grid_node (m:=220) (d:=138) (Q:=3) (c:=69450566984471031143896807361185801015626371945518091473004570) (depth:=4) b12_l2_k224_417.1 b12_l2_k224_420.2 (by decide)
private theorem b12_l2_k224_422 : OddCensus 13479973333575319897333507543509815336818572211270286240551805124608 621077864114883893014003783258156482197750616021010083485801211 ∧ GridScore 10000000 13479973333575319897333507543509815336818572211270286240551805124608 37785090 :=
  check_grid_node (m:=216) (d:=136) (Q:=64) (c:=3826408189002032530135427691456341873703291324399689639913633) (depth:=4) b12_l2_k224_419.1 b12_l2_k224_421.2 (by decide)
private theorem b12_l2_k224_423 : OddCensus 20219960000362979846000261315264723005227858316905429360827707686912 831959714587763217002007910134166941971016685333853059448874401 ∧ GridScore 10000000 20219960000362979846000261315264723005227858316905429360827707686912 37785296 :=
  check_grid_node (m:=221) (d:=139) (Q:=3) (c:=110421405061640991962598521056273827514053440287478404428302230) (depth:=4) b12_l2_k224_420.1 b12_l2_k224_422.2 (by decide)
private theorem b12_l2_k224_424 : OddCensus 26959946667150639794667015087019630673637144422540572481103610249216 1213707625803055821928204091361213297877598299176350903174081283 ∧ GridScore 10000000 26959946667150639794667015087019630673637144422540572481103610249216 37785447 :=
  check_grid_node (m:=216) (d:=136) (Q:=128) (c:=3826408189002032530135427691456341873703291324399689639913633) (depth:=4) b12_l2_k224_421.1 b12_l2_k224_423.2 (by decide)
theorem verified_grid_b12_l2_k224_ : OddCensus 26959946667150639794667015087019630673637144422540572481103610249216 1213707625803055821928204091361213297877598299176350903174081283 ∧ GridScore 10000000 26959946667150639794667015087019630673637144422540572481103610249216 37785447 := b12_l2_k224_424
end CollatzLib.CycleShape
