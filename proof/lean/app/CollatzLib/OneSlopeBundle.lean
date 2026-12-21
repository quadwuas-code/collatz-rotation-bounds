import CollatzLib.WindowBundle
import CollatzLib.BasisFast17
namespace CollatzLib.CycleShape
set_option maxRecDepth 6000
set_option exponentiation.threshold 1000
set_option maxHeartbeats 6000000
/-- Finite verified census interpolation, NOT enumeration of possible cycles. Each row is a uniform arithmetic gate. -/
private theorem s3_b17_l8_k272_0 : OddCensus 131072 0 ∧ GridScore 10000000 131072 0 := by
  have z : OddCensus 131072 0:=OddCensus.base (fun n hp h=>basin131072 hp h)
  exact ⟨z,GridScore.base (by decide) z⟩
private theorem s3_b17_l8_k272_1 : OddCensus 147456 6612 ∧ GridScore 10000000 147456 56051 :=
  checked_bundle (m:=12) (d:=8) (J:=3) (z:=5) s3_b17_l8_k272_0.1 s3_b17_l8_k272_0.2 (by decide)
private theorem s3_b17_l8_k272_2 : OddCensus 163840 9557 ∧ GridScore 10000000 163840 120864 :=
  checked_bundle (m:=9) (d:=6) (J:=3) (z:=5) s3_b17_l8_k272_0.1 s3_b17_l8_k272_1.2 (by decide)
private theorem s3_b17_l8_k272_3 : OddCensus 180224 9998 ∧ GridScore 10000000 180224 176340 :=
  checked_bundle (m:=14) (d:=9) (J:=3) (z:=5) s3_b17_l8_k272_0.1 s3_b17_l8_k272_2.2 (by decide)
private theorem s3_b17_l8_k272_4 : OddCensus 196608 9998 ∧ GridScore 10000000 196608 222570 :=
  checked_bundle (m:=14) (d:=9) (J:=3) (z:=5) s3_b17_l8_k272_0.1 s3_b17_l8_k272_3.2 (by decide)
private theorem s3_b17_l8_k272_5 : OddCensus 212992 14427 ∧ GridScore 10000000 212992 279016 :=
  checked_bundle (m:=11) (d:=7) (J:=3) (z:=5) s3_b17_l8_k272_0.1 s3_b17_l8_k272_4.2 (by decide)
private theorem s3_b17_l8_k272_6 : OddCensus 229376 15238 ∧ GridScore 10000000 229376 330118 :=
  checked_bundle (m:=11) (d:=7) (J:=3) (z:=5) s3_b17_l8_k272_0.1 s3_b17_l8_k272_5.2 (by decide)
private theorem s3_b17_l8_k272_7 : OddCensus 245760 20960 ∧ GridScore 10000000 245760 391037 :=
  checked_bundle (m:=8) (d:=5) (J:=3) (z:=5) s3_b17_l8_k272_0.1 s3_b17_l8_k272_6.2 (by decide)
private theorem s3_b17_l8_k272_8 : OddCensus 262144 21052 ∧ GridScore 10000000 262144 444576 :=
  checked_bundle (m:=13) (d:=8) (J:=3) (z:=5) s3_b17_l8_k272_0.1 s3_b17_l8_k272_7.2 (by decide)
private theorem s3_b17_l8_k272_9 : OddCensus 294912 21108 ∧ GridScore 10000000 294912 534044 :=
  checked_bundle (m:=13) (d:=8) (J:=3) (z:=5) s3_b17_l8_k272_0.1 s3_b17_l8_k272_8.2 (by decide)
private theorem s3_b17_l8_k272_10 : OddCensus 327680 30226 ∧ GridScore 10000000 327680 636536 :=
  checked_bundle (m:=15) (d:=9) (J:=3) (z:=5) s3_b17_l8_k272_0.1 s3_b17_l8_k272_9.2 (by decide)
private theorem s3_b17_l8_k272_11 : OddCensus 360448 30226 ∧ GridScore 10000000 360448 720393 :=
  checked_bundle (m:=15) (d:=9) (J:=3) (z:=5) s3_b17_l8_k272_0.1 s3_b17_l8_k272_10.2 (by decide)
private theorem s3_b17_l8_k272_12 : OddCensus 393216 30226 ∧ GridScore 10000000 393216 790274 :=
  checked_bundle (m:=15) (d:=9) (J:=3) (z:=5) s3_b17_l8_k272_0.1 s3_b17_l8_k272_11.2 (by decide)
private theorem s3_b17_l8_k272_13 : OddCensus 425984 41660 ∧ GridScore 10000000 425984 871772 :=
  checked_bundle (m:=13) (d:=8) (J:=3) (z:=5) s3_b17_l8_k272_3.1 s3_b17_l8_k272_12.2 (by decide)
private theorem s3_b17_l8_k272_14 : OddCensus 458752 45122 ∧ GridScore 10000000 458752 947433 :=
  checked_bundle (m:=13) (d:=8) (J:=3) (z:=5) s3_b17_l8_k272_4.1 s3_b17_l8_k272_13.2 (by decide)
private theorem s3_b17_l8_k272_15 : OddCensus 491520 49607 ∧ GridScore 10000000 491520 1019523 :=
  checked_bundle (m:=13) (d:=8) (J:=3) (z:=5) s3_b17_l8_k272_5.1 s3_b17_l8_k272_14.2 (by decide)
private theorem s3_b17_l8_k272_16 : OddCensus 524288 53125 ∧ GridScore 10000000 524288 1087075 :=
  checked_bundle (m:=13) (d:=8) (J:=3) (z:=5) s3_b17_l8_k272_5.1 s3_b17_l8_k272_15.2 (by decide)
private theorem s3_b17_l8_k272_17 : OddCensus 589824 60220 ∧ GridScore 10000000 589824 1214698 :=
  checked_bundle (m:=14) (d:=9) (J:=3) (z:=5) s3_b17_l8_k272_11.1 s3_b17_l8_k272_16.2 (by decide)
private theorem s3_b17_l8_k272_18 : OddCensus 655360 70304 ∧ GridScore 10000000 655360 1333893 :=
  checked_bundle (m:=13) (d:=8) (J:=3) (z:=5) s3_b17_l8_k272_9.1 s3_b17_l8_k272_17.2 (by decide)
private theorem s3_b17_l8_k272_19 : OddCensus 720896 73878 ∧ GridScore 10000000 720896 1436374 :=
  checked_bundle (m:=13) (d:=8) (J:=3) (z:=5) s3_b17_l8_k272_9.1 s3_b17_l8_k272_18.2 (by decide)
private theorem s3_b17_l8_k272_20 : OddCensus 786432 74354 ∧ GridScore 10000000 786432 1522325 :=
  checked_bundle (m:=16) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_11.1 s3_b17_l8_k272_19.2 (by decide)
private theorem s3_b17_l8_k272_21 : OddCensus 851968 93494 ∧ GridScore 10000000 851968 1613775 :=
  checked_bundle (m:=13) (d:=8) (J:=3) (z:=5) s3_b17_l8_k272_11.1 s3_b17_l8_k272_20.2 (by decide)
private theorem s3_b17_l8_k272_22 : OddCensus 917504 96673 ∧ GridScore 10000000 917504 1694826 :=
  checked_bundle (m:=15) (d:=9) (J:=3) (z:=5) s3_b17_l8_k272_9.1 s3_b17_l8_k272_21.2 (by decide)
private theorem s3_b17_l8_k272_23 : OddCensus 983040 111314 ∧ GridScore 10000000 983040 1775708 :=
  checked_bundle (m:=16) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_14.1 s3_b17_l8_k272_22.2 (by decide)
private theorem s3_b17_l8_k272_24 : OddCensus 1048576 115799 ∧ GridScore 10000000 1048576 1849332 :=
  checked_bundle (m:=16) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_15.1 s3_b17_l8_k272_23.2 (by decide)
private theorem s3_b17_l8_k272_25 : OddCensus 1179648 120904 ∧ GridScore 10000000 1179648 1977447 :=
  checked_bundle (m:=15) (d:=9) (J:=3) (z:=5) s3_b17_l8_k272_11.1 s3_b17_l8_k272_24.2 (by decide)
private theorem s3_b17_l8_k272_26 : OddCensus 1310720 147451 ∧ GridScore 10000000 1310720 2102443 :=
  checked_bundle (m:=15) (d:=9) (J:=3) (z:=5) s3_b17_l8_k272_13.1 s3_b17_l8_k272_25.2 (by decide)
private theorem s3_b17_l8_k272_27 : OddCensus 1441792 158238 ∧ GridScore 10000000 1441792 2212194 :=
  checked_bundle (m:=17) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_10.1 s3_b17_l8_k272_26.2 (by decide)
private theorem s3_b17_l8_k272_28 : OddCensus 1572864 158238 ∧ GridScore 10000000 1572864 2303654 :=
  checked_bundle (m:=17) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_11.1 s3_b17_l8_k272_27.2 (by decide)
private theorem s3_b17_l8_k272_29 : OddCensus 1703936 184296 ∧ GridScore 10000000 1703936 2393787 :=
  checked_bundle (m:=16) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_20.1 s3_b17_l8_k272_28.2 (by decide)
private theorem s3_b17_l8_k272_30 : OddCensus 1835008 203814 ∧ GridScore 10000000 1835008 2479226 :=
  checked_bundle (m:=16) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_21.1 s3_b17_l8_k272_29.2 (by decide)
private theorem s3_b17_l8_k272_31 : OddCensus 1966080 221434 ∧ GridScore 10000000 1966080 2559674 :=
  checked_bundle (m:=15) (d:=9) (J:=3) (z:=5) s3_b17_l8_k272_18.1 s3_b17_l8_k272_30.2 (by decide)
private theorem s3_b17_l8_k272_32 : OddCensus 2097152 236547 ∧ GridScore 10000000 2097152 2634871 :=
  checked_bundle (m:=15) (d:=9) (J:=3) (z:=5) s3_b17_l8_k272_18.1 s3_b17_l8_k272_31.2 (by decide)
private theorem s3_b17_l8_k272_33 : OddCensus 2359296 253288 ∧ GridScore 10000000 2359296 2769068 :=
  checked_bundle (m:=16) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_25.1 s3_b17_l8_k272_32.2 (by decide)
private theorem s3_b17_l8_k272_34 : OddCensus 2621440 287773 ∧ GridScore 10000000 2621440 2891043 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_22.1 s3_b17_l8_k272_33.2 (by decide)
private theorem s3_b17_l8_k272_35 : OddCensus 2883584 302414 ∧ GridScore 10000000 2883584 2995918 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_23.1 s3_b17_l8_k272_34.2 (by decide)
private theorem s3_b17_l8_k272_36 : OddCensus 3145728 312004 ∧ GridScore 10000000 3145728 3086085 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_25.1 s3_b17_l8_k272_35.2 (by decide)
private theorem s3_b17_l8_k272_37 : OddCensus 3407872 356814 ∧ GridScore 10000000 3407872 3173338 :=
  checked_bundle (m:=16) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_28.1 s3_b17_l8_k272_36.2 (by decide)
private theorem s3_b17_l8_k272_38 : OddCensus 3670016 404558 ∧ GridScore 10000000 3670016 3258133 :=
  checked_bundle (m:=16) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_29.1 s3_b17_l8_k272_37.2 (by decide)
private theorem s3_b17_l8_k272_39 : OddCensus 3932160 424454 ∧ GridScore 10000000 3932160 3335237 :=
  checked_bundle (m:=16) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_30.1 s3_b17_l8_k272_38.2 (by decide)
private theorem s3_b17_l8_k272_40 : OddCensus 4194304 444888 ∧ GridScore 10000000 4194304 3405951 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_27.1 s3_b17_l8_k272_39.2 (by decide)
private theorem s3_b17_l8_k272_41 : OddCensus 4718592 504940 ∧ GridScore 10000000 4718592 3539715 :=
  checked_bundle (m:=17) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_25.1 s3_b17_l8_k272_40.2 (by decide)
private theorem s3_b17_l8_k272_42 : OddCensus 5242880 582016 ∧ GridScore 10000000 5242880 3663061 :=
  checked_bundle (m:=19) (d:=12) (J:=3) (z:=5) s3_b17_l8_k272_35.1 s3_b17_l8_k272_41.2 (by decide)
private theorem s3_b17_l8_k272_43 : OddCensus 5767168 591606 ∧ GridScore 10000000 5767168 3765643 :=
  checked_bundle (m:=19) (d:=12) (J:=3) (z:=5) s3_b17_l8_k272_36.1 s3_b17_l8_k272_42.2 (by decide)
private theorem s3_b17_l8_k272_44 : OddCensus 6291456 635488 ∧ GridScore 10000000 6291456 3857469 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_33.1 s3_b17_l8_k272_43.2 (by decide)
private theorem s3_b17_l8_k272_45 : OddCensus 6815744 708778 ∧ GridScore 10000000 6815744 3944129 :=
  checked_bundle (m:=16) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_36.1 s3_b17_l8_k272_44.2 (by decide)
private theorem s3_b17_l8_k272_46 : OddCensus 7340032 765523 ∧ GridScore 10000000 7340032 4024356 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_34.1 s3_b17_l8_k272_45.2 (by decide)
private theorem s3_b17_l8_k272_47 : OddCensus 7864320 843874 ∧ GridScore 10000000 7864320 4101002 :=
  checked_bundle (m:=17) (d:=10) (J:=3) (z:=5) s3_b17_l8_k272_30.1 s3_b17_l8_k272_46.2 (by decide)
private theorem s3_b17_l8_k272_48 : OddCensus 8388608 873773 ∧ GridScore 10000000 8388608 4170444 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_35.1 s3_b17_l8_k272_47.2 (by decide)
private theorem s3_b17_l8_k272_49 : OddCensus 9437184 930114 ∧ GridScore 10000000 9437184 4293643 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_37.1 s3_b17_l8_k272_48.2 (by decide)
private theorem s3_b17_l8_k272_50 : OddCensus 10485760 1073408 ∧ GridScore 10000000 10485760 4407386 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_38.1 s3_b17_l8_k272_49.2 (by decide)
private theorem s3_b17_l8_k272_51 : OddCensus 11534336 1128276 ∧ GridScore 10000000 11534336 4505205 :=
  checked_bundle (m:=20) (d:=12) (J:=3) (z:=5) s3_b17_l8_k272_36.1 s3_b17_l8_k272_50.2 (by decide)
private theorem s3_b17_l8_k272_52 : OddCensus 12582912 1173086 ∧ GridScore 10000000 12582912 4589959 :=
  checked_bundle (m:=20) (d:=12) (J:=3) (z:=5) s3_b17_l8_k272_37.1 s3_b17_l8_k272_51.2 (by decide)
private theorem s3_b17_l8_k272_53 : OddCensus 13631488 1364890 ∧ GridScore 10000000 13631488 4673399 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_41.1 s3_b17_l8_k272_52.2 (by decide)
private theorem s3_b17_l8_k272_54 : OddCensus 14680064 1535575 ∧ GridScore 10000000 14680064 4753863 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_42.1 s3_b17_l8_k272_53.2 (by decide)
private theorem s3_b17_l8_k272_55 : OddCensus 15728640 1547106 ∧ GridScore 10000000 15728640 4824122 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_43.1 s3_b17_l8_k272_54.2 (by decide)
private theorem s3_b17_l8_k272_56 : OddCensus 16777216 1642656 ∧ GridScore 10000000 16777216 4889396 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_43.1 s3_b17_l8_k272_55.2 (by decide)
private theorem s3_b17_l8_k272_57 : OddCensus 18874368 1855378 ∧ GridScore 10000000 18874368 5012273 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_45.1 s3_b17_l8_k272_56.2 (by decide)
private theorem s3_b17_l8_k272_58 : OddCensus 20971520 2091685 ∧ GridScore 10000000 20971520 5123095 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_48.1 s3_b17_l8_k272_57.2 (by decide)
private theorem s3_b17_l8_k272_59 : OddCensus 23068672 2148026 ∧ GridScore 10000000 23068672 5216210 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_49.1 s3_b17_l8_k272_58.2 (by decide)
private theorem s3_b17_l8_k272_60 : OddCensus 25165824 2291320 ∧ GridScore 10000000 25165824 5298982 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_50.1 s3_b17_l8_k272_59.2 (by decide)
private theorem s3_b17_l8_k272_61 : OddCensus 27262976 2648073 ∧ GridScore 10000000 27262976 5379925 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_49.1 s3_b17_l8_k272_60.2 (by decide)
private theorem s3_b17_l8_k272_62 : OddCensus 29360128 2884554 ∧ GridScore 10000000 29360128 5455500 :=
  checked_bundle (m:=20) (d:=12) (J:=3) (z:=5) s3_b17_l8_k272_47.1 s3_b17_l8_k272_61.2 (by decide)
private theorem s3_b17_l8_k272_63 : OddCensus 31457280 2999954 ∧ GridScore 10000000 31457280 5523619 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_52.1 s3_b17_l8_k272_62.2 (by decide)
private theorem s3_b17_l8_k272_64 : OddCensus 33554432 3191758 ∧ GridScore 10000000 33554432 5587034 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_53.1 s3_b17_l8_k272_63.2 (by decide)
private theorem s3_b17_l8_k272_65 : OddCensus 37748736 3522224 ∧ GridScore 10000000 37748736 5703668 :=
  checked_bundle (m:=20) (d:=12) (J:=3) (z:=5) s3_b17_l8_k272_50.1 s3_b17_l8_k272_64.2 (by decide)
private theorem s3_b17_l8_k272_66 : OddCensus 41943040 3985228 ∧ GridScore 10000000 41943040 5809241 :=
  checked_bundle (m:=20) (d:=12) (J:=3) (z:=5) s3_b17_l8_k272_51.1 s3_b17_l8_k272_65.2 (by decide)
private theorem s3_b17_l8_k272_67 : OddCensus 46137344 4291202 ∧ GridScore 10000000 46137344 5902251 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_57.1 s3_b17_l8_k272_66.2 (by decide)
private theorem s3_b17_l8_k272_68 : OddCensus 50331648 4524340 ∧ GridScore 10000000 50331648 5983970 :=
  checked_bundle (m:=22) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_50.1 s3_b17_l8_k272_67.2 (by decide)
private theorem s3_b17_l8_k272_69 : OddCensus 54525952 5123849 ∧ GridScore 10000000 54525952 6062280 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_58.1 s3_b17_l8_k272_68.2 (by decide)
private theorem s3_b17_l8_k272_70 : OddCensus 58720256 5192806 ∧ GridScore 10000000 58720256 6130306 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_59.1 s3_b17_l8_k272_69.2 (by decide)
private theorem s3_b17_l8_k272_71 : OddCensus 62914560 5724016 ∧ GridScore 10000000 62914560 6195293 :=
  checked_bundle (m:=20) (d:=12) (J:=3) (z:=5) s3_b17_l8_k272_56.1 s3_b17_l8_k272_70.2 (by decide)
private theorem s3_b17_l8_k272_72 : OddCensus 67108864 6256676 ∧ GridScore 10000000 67108864 6257448 :=
  checked_bundle (m:=18) (d:=11) (J:=3) (z:=5) s3_b17_l8_k272_59.1 s3_b17_l8_k272_71.2 (by decide)
private theorem s3_b17_l8_k272_73 : OddCensus 75497472 6538290 ∧ GridScore 10000000 75497472 6365702 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_62.1 s3_b17_l8_k272_72.2 (by decide)
private theorem s3_b17_l8_k272_74 : OddCensus 83886080 7454450 ∧ GridScore 10000000 83886080 6464440 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_64.1 s3_b17_l8_k272_73.2 (by decide)
private theorem s3_b17_l8_k272_75 : OddCensus 92274688 7884219 ∧ GridScore 10000000 92274688 6549883 :=
  checked_bundle (m:=23) (d:=14) (J:=3) (z:=5) s3_b17_l8_k272_61.1 s3_b17_l8_k272_74.2 (by decide)
private theorem s3_b17_l8_k272_76 : OddCensus 100663296 8120700 ∧ GridScore 10000000 100663296 6623222 :=
  checked_bundle (m:=23) (d:=14) (J:=3) (z:=5) s3_b17_l8_k272_62.1 s3_b17_l8_k272_75.2 (by decide)
private theorem s3_b17_l8_k272_77 : OddCensus 109051904 9465832 ∧ GridScore 10000000 109051904 6695557 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_66.1 s3_b17_l8_k272_76.2 (by decide)
private theorem s3_b17_l8_k272_78 : OddCensus 117440512 10368146 ∧ GridScore 10000000 117440512 6763468 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_67.1 s3_b17_l8_k272_77.2 (by decide)
private theorem s3_b17_l8_k272_79 : OddCensus 125829120 10613900 ∧ GridScore 10000000 125829120 6823720 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_68.1 s3_b17_l8_k272_78.2 (by decide)
private theorem s3_b17_l8_k272_80 : OddCensus 134217728 11822365 ∧ GridScore 10000000 134217728 6882443 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_69.1 s3_b17_l8_k272_79.2 (by decide)
private theorem s3_b17_l8_k272_81 : OddCensus 150994944 12500278 ∧ GridScore 10000000 150994944 6985926 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_70.1 s3_b17_l8_k272_80.2 (by decide)
private theorem s3_b17_l8_k272_82 : OddCensus 167772160 14348718 ∧ GridScore 10000000 167772160 7080954 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_73.1 s3_b17_l8_k272_81.2 (by decide)
private theorem s3_b17_l8_k272_83 : OddCensus 184549376 15264878 ∧ GridScore 10000000 184549376 7163669 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_74.1 s3_b17_l8_k272_82.2 (by decide)
private theorem s3_b17_l8_k272_84 : OddCensus 201326592 15665098 ∧ GridScore 10000000 201326592 7234405 :=
  checked_bundle (m:=23) (d:=14) (J:=3) (z:=5) s3_b17_l8_k272_70.1 s3_b17_l8_k272_83.2 (by decide)
private theorem s3_b17_l8_k272_85 : OddCensus 218103808 18403042 ∧ GridScore 10000000 218103808 7304720 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_74.1 s3_b17_l8_k272_84.2 (by decide)
private theorem s3_b17_l8_k272_86 : OddCensus 234881024 19347041 ∧ GridScore 10000000 234881024 7368082 :=
  checked_bundle (m:=23) (d:=14) (J:=3) (z:=5) s3_b17_l8_k272_72.1 s3_b17_l8_k272_85.2 (by decide)
private theorem s3_b17_l8_k272_87 : OddCensus 251658240 20299820 ∧ GridScore 10000000 251658240 7425700 :=
  checked_bundle (m:=21) (d:=13) (J:=3) (z:=5) s3_b17_l8_k272_76.1 s3_b17_l8_k272_86.2 (by decide)
private theorem s3_b17_l8_k272_88 : OddCensus 268435456 22083788 ∧ GridScore 10000000 268435456 7480546 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_78.1 s3_b17_l8_k272_87.2 (by decide)
private theorem s3_b17_l8_k272_89 : OddCensus 301989888 23592657 ∧ GridScore 10000000 301989888 7578201 :=
  checked_bundle (m:=23) (d:=14) (J:=3) (z:=5) s3_b17_l8_k272_75.1 s3_b17_l8_k272_88.2 (by decide)
private theorem s3_b17_l8_k272_90 : OddCensus 335544320 26447211 ∧ GridScore 10000000 335544320 7665778 :=
  checked_bundle (m:=23) (d:=14) (J:=3) (z:=5) s3_b17_l8_k272_76.1 s3_b17_l8_k272_89.2 (by decide)
private theorem s3_b17_l8_k272_91 : OddCensus 369098752 29739126 ∧ GridScore 10000000 369098752 7746351 :=
  checked_bundle (m:=25) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_74.1 s3_b17_l8_k272_90.2 (by decide)
private theorem s3_b17_l8_k272_92 : OddCensus 402653184 30168895 ∧ GridScore 10000000 402653184 7814465 :=
  checked_bundle (m:=25) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_75.1 s3_b17_l8_k272_91.2 (by decide)
private theorem s3_b17_l8_k272_93 : OddCensus 436207616 34176557 ∧ GridScore 10000000 436207616 7879757 :=
  checked_bundle (m:=23) (d:=14) (J:=3) (z:=5) s3_b17_l8_k272_79.1 s3_b17_l8_k272_92.2 (by decide)
private theorem s3_b17_l8_k272_94 : OddCensus 469762048 35191168 ∧ GridScore 10000000 469762048 7937383 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_84.1 s3_b17_l8_k272_93.2 (by decide)
private theorem s3_b17_l8_k272_95 : OddCensus 503316480 38681008 ∧ GridScore 10000000 503316480 7992278 :=
  checked_bundle (m:=23) (d:=14) (J:=3) (z:=5) s3_b17_l8_k272_81.1 s3_b17_l8_k272_94.2 (by decide)
private theorem s3_b17_l8_k272_96 : OddCensus 536870912 42696165 ∧ GridScore 10000000 536870912 8045297 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_86.1 s3_b17_l8_k272_95.2 (by decide)
private theorem s3_b17_l8_k272_97 : OddCensus 603979776 45515072 ∧ GridScore 10000000 603979776 8139496 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_88.1 s3_b17_l8_k272_96.2 (by decide)
private theorem s3_b17_l8_k272_98 : OddCensus 671088640 50929155 ∧ GridScore 10000000 671088640 8223819 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_89.1 s3_b17_l8_k272_97.2 (by decide)
private theorem s3_b17_l8_k272_99 : OddCensus 738197504 54051052 ∧ GridScore 10000000 738197504 8297040 :=
  checked_bundle (m:=26) (d:=16) (J:=3) (z:=5) s3_b17_l8_k272_87.1 s3_b17_l8_k272_98.2 (by decide)
private theorem s3_b17_l8_k272_100 : OddCensus 805306368 55835020 ∧ GridScore 10000000 805306368 8360071 :=
  checked_bundle (m:=26) (d:=16) (J:=3) (z:=5) s3_b17_l8_k272_88.1 s3_b17_l8_k272_99.2 (by decide)
private theorem s3_b17_l8_k272_101 : OddCensus 872415232 65315821 ∧ GridScore 10000000 872415232 8422461 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_92.1 s3_b17_l8_k272_100.2 (by decide)
private theorem s3_b17_l8_k272_102 : OddCensus 939524096 69138875 ∧ GridScore 10000000 939524096 8479069 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_92.1 s3_b17_l8_k272_101.2 (by decide)
private theorem s3_b17_l8_k272_103 : OddCensus 1006632960 73228697 ∧ GridScore 10000000 1006632960 8531031 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_93.1 s3_b17_l8_k272_102.2 (by decide)
private theorem s3_b17_l8_k272_104 : OddCensus 1073741824 78148522 ∧ GridScore 10000000 1073741824 8579552 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_94.1 s3_b17_l8_k272_103.2 (by decide)
private theorem s3_b17_l8_k272_105 : OddCensus 1207959552 88937816 ∧ GridScore 10000000 1207959552 8671586 :=
  checked_bundle (m:=25) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_88.1 s3_b17_l8_k272_104.2 (by decide)
private theorem s3_b17_l8_k272_106 : OddCensus 1342177280 100105908 ∧ GridScore 10000000 1342177280 8754458 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_97.1 s3_b17_l8_k272_105.2 (by decide)
private theorem s3_b17_l8_k272_107 : OddCensus 1476395008 104389500 ∧ GridScore 10000000 1476395008 8825164 :=
  checked_bundle (m:=27) (d:=17) (J:=3) (z:=5) s3_b17_l8_k272_99.1 s3_b17_l8_k272_106.2 (by decide)
private theorem s3_b17_l8_k272_108 : OddCensus 1610612736 106173468 ∧ GridScore 10000000 1610612736 8885093 :=
  checked_bundle (m:=27) (d:=17) (J:=3) (z:=5) s3_b17_l8_k272_100.1 s3_b17_l8_k272_107.2 (by decide)
private theorem s3_b17_l8_k272_109 : OddCensus 1744830464 126046712 ∧ GridScore 10000000 1744830464 8945294 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_100.1 s3_b17_l8_k272_108.2 (by decide)
private theorem s3_b17_l8_k272_110 : OddCensus 1879048192 129893152 ∧ GridScore 10000000 1879048192 8998469 :=
  checked_bundle (m:=26) (d:=16) (J:=3) (z:=5) s3_b17_l8_k272_97.1 s3_b17_l8_k272_109.2 (by decide)
private theorem s3_b17_l8_k272_111 : OddCensus 2013265920 143420101 ∧ GridScore 10000000 2013265920 9049353 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_101.1 s3_b17_l8_k272_110.2 (by decide)
private theorem s3_b17_l8_k272_112 : OddCensus 2147483648 153656194 ∧ GridScore 10000000 2147483648 9097055 :=
  checked_bundle (m:=27) (d:=17) (J:=3) (z:=5) s3_b17_l8_k272_104.1 s3_b17_l8_k272_111.2 (by decide)
private theorem s3_b17_l8_k272_113 : OddCensus 2415919104 157088716 ∧ GridScore 10000000 2415919104 9178333 :=
  checked_bundle (m:=26) (d:=16) (J:=3) (z:=5) s3_b17_l8_k272_100.1 s3_b17_l8_k272_112.2 (by decide)
private theorem s3_b17_l8_k272_114 : OddCensus 2684354560 183445133 ∧ GridScore 10000000 2684354560 9254265 :=
  checked_bundle (m:=26) (d:=16) (J:=3) (z:=5) s3_b17_l8_k272_101.1 s3_b17_l8_k272_113.2 (by decide)
private theorem s3_b17_l8_k272_115 : OddCensus 2952790016 198472560 ∧ GridScore 10000000 2952790016 9321481 :=
  checked_bundle (m:=28) (d:=17) (J:=3) (z:=5) s3_b17_l8_k272_99.1 s3_b17_l8_k272_114.2 (by decide)
private theorem s3_b17_l8_k272_116 : OddCensus 3221225472 200256528 ∧ GridScore 10000000 3221225472 9377998 :=
  checked_bundle (m:=28) (d:=17) (J:=3) (z:=5) s3_b17_l8_k272_100.1 s3_b17_l8_k272_115.2 (by decide)
private theorem s3_b17_l8_k272_117 : OddCensus 3489660928 240818360 ∧ GridScore 10000000 3489660928 9435506 :=
  checked_bundle (m:=26) (d:=16) (J:=3) (z:=5) s3_b17_l8_k272_105.1 s3_b17_l8_k272_116.2 (by decide)
private theorem s3_b17_l8_k272_118 : OddCensus 3758096384 254489440 ∧ GridScore 10000000 3758096384 9487597 :=
  checked_bundle (m:=24) (d:=15) (J:=3) (z:=5) s3_b17_l8_k272_108.1 s3_b17_l8_k272_117.2 (by decide)
private theorem s3_b17_l8_k272_119 : OddCensus 4026531840 268862068 ∧ GridScore 10000000 4026531840 9535292 :=
  checked_bundle (m:=26) (d:=16) (J:=3) (z:=5) s3_b17_l8_k272_106.1 s3_b17_l8_k272_118.2 (by decide)
private theorem s3_b17_l8_k272_120 : OddCensus 4294967296 290021276 ∧ GridScore 10000000 4294967296 9580310 :=
  checked_bundle (m:=26) (d:=16) (J:=3) (z:=5) s3_b17_l8_k272_107.1 s3_b17_l8_k272_119.2 (by decide)
private theorem s3_b17_l8_k272_121 : OddCensus 4831838208 308104060 ∧ GridScore 10000000 4831838208 9660017 :=
  checked_bundle (m:=27) (d:=17) (J:=3) (z:=5) s3_b17_l8_k272_113.1 s3_b17_l8_k272_120.2 (by decide)
private theorem s3_b17_l8_k272_122 : OddCensus 5368709120 359629701 ∧ GridScore 10000000 5368709120 9734447 :=
  checked_bundle (m:=27) (d:=17) (J:=3) (z:=5) s3_b17_l8_k272_114.1 s3_b17_l8_k272_121.2 (by decide)
private theorem s3_b17_l8_k272_123 : OddCensus 5905580032 372080934 ∧ GridScore 10000000 5905580032 9797452 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_112.1 s3_b17_l8_k272_122.2 (by decide)
private theorem s3_b17_l8_k272_124 : OddCensus 6442450944 375513456 ∧ GridScore 10000000 6442450944 9850441 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_113.1 s3_b17_l8_k272_123.2 (by decide)
private theorem s3_b17_l8_k272_125 : OddCensus 6979321856 460459147 ∧ GridScore 10000000 6979321856 9905420 :=
  checked_bundle (m:=26) (d:=16) (J:=3) (z:=5) s3_b17_l8_k272_113.1 s3_b17_l8_k272_124.2 (by decide)
private theorem s3_b17_l8_k272_126 : OddCensus 7516192768 477725420 ∧ GridScore 10000000 7516192768 9954312 :=
  checked_bundle (m:=26) (d:=16) (J:=3) (z:=5) s3_b17_l8_k272_113.1 s3_b17_l8_k272_125.2 (by decide)
private theorem s3_b17_l8_k272_127 : OddCensus 8053063680 520554308 ∧ GridScore 10000000 8053063680 10000484 :=
  checked_bundle (m:=27) (d:=17) (J:=3) (z:=5) s3_b17_l8_k272_119.1 s3_b17_l8_k272_126.2 (by decide)
private theorem s3_b17_l8_k272_128 : OddCensus 8589934592 527893638 ∧ GridScore 10000000 8589934592 10041454 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_116.1 s3_b17_l8_k272_127.2 (by decide)
private theorem s3_b17_l8_k272_129 : OddCensus 9663676416 590353240 ∧ GridScore 10000000 9663676416 10117817 :=
  checked_bundle (m:=28) (d:=17) (J:=3) (z:=5) s3_b17_l8_k272_113.1 s3_b17_l8_k272_128.2 (by decide)
private theorem s3_b17_l8_k272_130 : OddCensus 10737418240 688920411 ∧ GridScore 10000000 10737418240 10189107 :=
  checked_bundle (m:=28) (d:=17) (J:=3) (z:=5) s3_b17_l8_k272_114.1 s3_b17_l8_k272_129.2 (by decide)
private theorem s3_b17_l8_k272_131 : OddCensus 11811160064 701274958 ∧ GridScore 10000000 11811160064 10248481 :=
  checked_bundle (m:=30) (d:=19) (J:=3) (z:=5) s3_b17_l8_k272_124.1 s3_b17_l8_k272_130.2 (by decide)
private theorem s3_b17_l8_k272_132 : OddCensus 12884901888 744953540 ∧ GridScore 10000000 12884901888 10301042 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_121.1 s3_b17_l8_k272_131.2 (by decide)
private theorem s3_b17_l8_k272_133 : OddCensus 13958643712 890715146 ∧ GridScore 10000000 13958643712 10354218 :=
  checked_bundle (m:=28) (d:=17) (J:=3) (z:=5) s3_b17_l8_k272_117.1 s3_b17_l8_k272_132.2 (by decide)
private theorem s3_b17_l8_k272_134 : OddCensus 15032385536 918142784 ∧ GridScore 10000000 15032385536 10401201 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_123.1 s3_b17_l8_k272_133.2 (by decide)
private theorem s3_b17_l8_k272_135 : OddCensus 16106127360 990969608 ∧ GridScore 10000000 16106127360 10445150 :=
  checked_bundle (m:=28) (d:=17) (J:=3) (z:=5) s3_b17_l8_k272_119.1 s3_b17_l8_k272_134.2 (by decide)
private theorem s3_b17_l8_k272_136 : OddCensus 17179869184 1028253670 ∧ GridScore 10000000 17179869184 10485052 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_124.1 s3_b17_l8_k272_135.2 (by decide)
private theorem s3_b17_l8_k272_137 : OddCensus 19327352832 1115733367 ∧ GridScore 10000000 19327352832 10557213 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_125.1 s3_b17_l8_k272_136.2 (by decide)
private theorem s3_b17_l8_k272_138 : OddCensus 21474836480 1285040898 ∧ GridScore 10000000 21474836480 10623702 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_127.1 s3_b17_l8_k272_137.2 (by decide)
private theorem s3_b17_l8_k272_139 : OddCensus 23622320128 1314340950 ∧ GridScore 10000000 23622320128 10679342 :=
  checked_bundle (m:=31) (d:=19) (J:=3) (z:=5) s3_b17_l8_k272_124.1 s3_b17_l8_k272_138.2 (by decide)
private theorem s3_b17_l8_k272_140 : OddCensus 25769803776 1399286641 ∧ GridScore 10000000 25769803776 10728706 :=
  checked_bundle (m:=31) (d:=19) (J:=3) (z:=5) s3_b17_l8_k272_125.1 s3_b17_l8_k272_139.2 (by decide)
private theorem s3_b17_l8_k272_141 : OddCensus 27917287424 1671831741 ∧ GridScore 10000000 27917287424 10778611 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_130.1 s3_b17_l8_k272_140.2 (by decide)
private theorem s3_b17_l8_k272_142 : OddCensus 30064771072 1790864652 ∧ GridScore 10000000 30064771072 10824432 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_131.1 s3_b17_l8_k272_141.2 (by decide)
private theorem s3_b17_l8_k272_143 : OddCensus 32212254720 1793398658 ∧ GridScore 10000000 32212254720 10864200 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_131.1 s3_b17_l8_k272_142.2 (by decide)
private theorem s3_b17_l8_k272_144 : OddCensus 34359738368 1946289610 ∧ GridScore 10000000 34359738368 10901963 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_132.1 s3_b17_l8_k272_143.2 (by decide)
private theorem s3_b17_l8_k272_145 : OddCensus 38654705664 2201263586 ∧ GridScore 10000000 38654705664 10973147 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_133.1 s3_b17_l8_k272_144.2 (by decide)
private theorem s3_b17_l8_k272_146 : OddCensus 42949672960 2454506207 ∧ GridScore 10000000 42949672960 11036646 :=
  checked_bundle (m:=30) (d:=19) (J:=3) (z:=5) s3_b17_l8_k272_139.1 s3_b17_l8_k272_145.2 (by decide)
private theorem s3_b17_l8_k272_147 : OddCensus 47244640256 2534039841 ∧ GridScore 10000000 47244640256 11090283 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_137.1 s3_b17_l8_k272_146.2 (by decide)
private theorem s3_b17_l8_k272_148 : OddCensus 51539607552 2703347372 ∧ GridScore 10000000 51539607552 11137967 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_138.1 s3_b17_l8_k272_147.2 (by decide)
private theorem s3_b17_l8_k272_149 : OddCensus 55834574848 3248329552 ∧ GridScore 10000000 55834574848 11186449 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_138.1 s3_b17_l8_k272_148.2 (by decide)
private theorem s3_b17_l8_k272_150 : OddCensus 60129542144 3375322405 ∧ GridScore 10000000 60129542144 11229630 :=
  checked_bundle (m:=31) (d:=19) (J:=3) (z:=5) s3_b17_l8_k272_136.1 s3_b17_l8_k272_149.2 (by decide)
private theorem s3_b17_l8_k272_151 : OddCensus 64424509440 3498588350 ∧ GridScore 10000000 64424509440 11268420 :=
  checked_bundle (m:=29) (d:=18) (J:=3) (z:=5) s3_b17_l8_k272_139.1 s3_b17_l8_k272_150.2 (by decide)
private theorem s3_b17_l8_k272_152 : OddCensus 68719476736 3799291452 ∧ GridScore 10000000 68719476736 11305278 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_141.1 s3_b17_l8_k272_151.2 (by decide)
private theorem s3_b17_l8_k272_153 : OddCensus 77309411328 4101523380 ∧ GridScore 10000000 77309411328 11371595 :=
  checked_bundle (m:=31) (d:=19) (J:=3) (z:=5) s3_b17_l8_k272_138.1 s3_b17_l8_k272_152.2 (by decide)
private theorem s3_b17_l8_k272_154 : OddCensus 85899345920 4600237179 ∧ GridScore 10000000 85899345920 11431100 :=
  checked_bundle (m:=31) (d:=19) (J:=3) (z:=5) s3_b17_l8_k272_139.1 s3_b17_l8_k272_153.2 (by decide)
private theorem s3_b17_l8_k272_155 : OddCensus 94489280512 5037876534 ∧ GridScore 10000000 94489280512 11484417 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_145.1 s3_b17_l8_k272_154.2 (by decide)
private theorem s3_b17_l8_k272_156 : OddCensus 103079215104 5288817502 ∧ GridScore 10000000 103079215104 11531061 :=
  checked_bundle (m:=33) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_138.1 s3_b17_l8_k272_155.2 (by decide)
private theorem s3_b17_l8_k272_157 : OddCensus 111669149696 6018122381 ∧ GridScore 10000000 111669149696 11575972 :=
  checked_bundle (m:=31) (d:=19) (J:=3) (z:=5) s3_b17_l8_k272_143.1 s3_b17_l8_k272_156.2 (by decide)
private theorem s3_b17_l8_k272_158 : OddCensus 120259084288 6249113557 ∧ GridScore 10000000 120259084288 11615945 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_148.1 s3_b17_l8_k272_157.2 (by decide)
private theorem s3_b17_l8_k272_159 : OddCensus 128849018880 6895401056 ∧ GridScore 10000000 128849018880 11654171 :=
  checked_bundle (m:=31) (d:=19) (J:=3) (z:=5) s3_b17_l8_k272_145.1 s3_b17_l8_k272_158.2 (by decide)
private theorem s3_b17_l8_k272_160 : OddCensus 137438953472 7364814803 ∧ GridScore 10000000 137438953472 11689896 :=
  checked_bundle (m:=31) (d:=19) (J:=3) (z:=5) s3_b17_l8_k272_145.1 s3_b17_l8_k272_159.2 (by decide)
private theorem s3_b17_l8_k272_161 : OddCensus 154618822656 7753507772 ∧ GridScore 10000000 154618822656 11752579 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_151.1 s3_b17_l8_k272_160.2 (by decide)
private theorem s3_b17_l8_k272_162 : OddCensus 171798691840 9065596039 ∧ GridScore 10000000 171798691840 11811211 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_153.1 s3_b17_l8_k272_161.2 (by decide)
private theorem s3_b17_l8_k272_163 : OddCensus 188978561024 9494392311 ∧ GridScore 10000000 188978561024 11861452 :=
  checked_bundle (m:=34) (d:=21) (J:=3) (z:=5) s3_b17_l8_k272_150.1 s3_b17_l8_k272_162.2 (by decide)
private theorem s3_b17_l8_k272_164 : OddCensus 206158430208 9617658256 ∧ GridScore 10000000 206158430208 11903863 :=
  checked_bundle (m:=34) (d:=21) (J:=3) (z:=5) s3_b17_l8_k272_151.1 s3_b17_l8_k272_163.2 (by decide)
private theorem s3_b17_l8_k272_165 : OddCensus 223338299392 11420255667 ∧ GridScore 10000000 223338299392 11946475 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_155.1 s3_b17_l8_k272_164.2 (by decide)
private theorem s3_b17_l8_k272_166 : OddCensus 240518168576 12363860098 ∧ GridScore 10000000 240518168576 11986018 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_156.1 s3_b17_l8_k272_165.2 (by decide)
private theorem s3_b17_l8_k272_167 : OddCensus 257698037760 13109654751 ∧ GridScore 10000000 257698037760 12022356 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_157.1 s3_b17_l8_k272_166.2 (by decide)
private theorem s3_b17_l8_k272_168 : OddCensus 274877906944 13778842038 ∧ GridScore 10000000 274877906944 12055775 :=
  checked_bundle (m:=34) (d:=21) (J:=3) (z:=5) s3_b17_l8_k272_154.1 s3_b17_l8_k272_167.2 (by decide)
private theorem s3_b17_l8_k272_169 : OddCensus 309237645312 15405239900 ∧ GridScore 10000000 309237645312 12118047 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_159.1 s3_b17_l8_k272_168.2 (by decide)
private theorem s3_b17_l8_k272_170 : OddCensus 343597383680 17665163316 ∧ GridScore 10000000 343597383680 12175172 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_161.1 s3_b17_l8_k272_169.2 (by decide)
private theorem s3_b17_l8_k272_171 : OddCensus 377957122048 18390806327 ∧ GridScore 10000000 377957122048 12223831 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_161.1 s3_b17_l8_k272_170.2 (by decide)
private theorem s3_b17_l8_k272_172 : OddCensus 412316860416 18730265317 ∧ GridScore 10000000 412316860416 12265129 :=
  checked_bundle (m:=35) (d:=22) (J:=3) (z:=5) s3_b17_l8_k272_163.1 s3_b17_l8_k272_171.2 (by decide)
private theorem s3_b17_l8_k272_173 : OddCensus 446676598784 22242660803 ∧ GridScore 10000000 446676598784 12306626 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_163.1 s3_b17_l8_k272_172.2 (by decide)
private theorem s3_b17_l8_k272_174 : OddCensus 481036337152 23051182537 ∧ GridScore 10000000 481036337152 12343488 :=
  checked_bundle (m:=34) (d:=21) (J:=3) (z:=5) s3_b17_l8_k272_161.1 s3_b17_l8_k272_173.2 (by decide)
private theorem s3_b17_l8_k272_175 : OddCensus 515396075520 25603320407 ∧ GridScore 10000000 515396075520 12378972 :=
  checked_bundle (m:=32) (d:=20) (J:=3) (z:=5) s3_b17_l8_k272_165.1 s3_b17_l8_k272_174.2 (by decide)
private theorem s3_b17_l8_k272_176 : OddCensus 549755813888 26963464260 ∧ GridScore 10000000 549755813888 12411670 :=
  checked_bundle (m:=35) (d:=22) (J:=3) (z:=5) s3_b17_l8_k272_167.1 s3_b17_l8_k272_175.2 (by decide)
private theorem s3_b17_l8_k272_177 : OddCensus 618475290624 27851602029 ∧ GridScore 10000000 618475290624 12467961 :=
  checked_bundle (m:=34) (d:=21) (J:=3) (z:=5) s3_b17_l8_k272_163.1 s3_b17_l8_k272_176.2 (by decide)
private theorem s3_b17_l8_k272_178 : OddCensus 687194767360 32837000338 ∧ GridScore 10000000 687194767360 12521055 :=
  checked_bundle (m:=34) (d:=21) (J:=3) (z:=5) s3_b17_l8_k272_165.1 s3_b17_l8_k272_177.2 (by decide)
private theorem s3_b17_l8_k272_179 : OddCensus 755914244096 35693328779 ∧ GridScore 10000000 755914244096 12568274 :=
  checked_bundle (m:=36) (d:=22) (J:=3) (z:=5) s3_b17_l8_k272_163.1 s3_b17_l8_k272_178.2 (by decide)
private theorem s3_b17_l8_k272_180 : OddCensus 824633720832 35693328779 ∧ GridScore 10000000 824633720832 12607623 :=
  checked_bundle (m:=36) (d:=22) (J:=3) (z:=5) s3_b17_l8_k272_163.1 s3_b17_l8_k272_179.2 (by decide)
private theorem s3_b17_l8_k272_181 : OddCensus 893353197568 41314656615 ∧ GridScore 10000000 893353197568 12646162 :=
  checked_bundle (m:=34) (d:=21) (J:=3) (z:=5) s3_b17_l8_k272_168.1 s3_b17_l8_k272_180.2 (by decide)
private theorem s3_b17_l8_k272_182 : OddCensus 962072674304 45332343318 ∧ GridScore 10000000 962072674304 12682408 :=
  checked_bundle (m:=35) (d:=22) (J:=3) (z:=5) s3_b17_l8_k272_173.1 s3_b17_l8_k272_181.2 (by decide)
private theorem s3_b17_l8_k272_183 : OddCensus 1030792151040 48260512846 ∧ GridScore 10000000 1030792151040 12715851 :=
  checked_bundle (m:=34) (d:=21) (J:=3) (z:=5) s3_b17_l8_k272_170.1 s3_b17_l8_k272_182.2 (by decide)
private theorem s3_b17_l8_k272_184 : OddCensus 1099511627776 51320047799 ∧ GridScore 10000000 1099511627776 12746968 :=
  checked_bundle (m:=34) (d:=21) (J:=3) (z:=5) s3_b17_l8_k272_170.1 s3_b17_l8_k272_183.2 (by decide)
private theorem s3_b17_l8_k272_185 : OddCensus 1236950581248 55105225763 ∧ GridScore 10000000 1236950581248 12802655 :=
  checked_bundle (m:=34) (d:=21) (J:=3) (z:=5) s3_b17_l8_k272_171.1 s3_b17_l8_k272_184.2 (by decide)
private theorem s3_b17_l8_k272_186 : OddCensus 1374389534720 63025617371 ∧ GridScore 10000000 1374389534720 12853608 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_174.1 s3_b17_l8_k272_185.2 (by decide)
private theorem s3_b17_l8_k272_187 : OddCensus 1511828488192 66937899094 ∧ GridScore 10000000 1511828488192 12897885 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_176.1 s3_b17_l8_k272_186.2 (by decide)
private theorem s3_b17_l8_k272_188 : OddCensus 1649267441664 67826036863 ∧ GridScore 10000000 1649267441664 12935272 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_177.1 s3_b17_l8_k272_187.2 (by decide)
private theorem s3_b17_l8_k272_189 : OddCensus 1786706395136 77254757306 ∧ GridScore 10000000 1786706395136 12971305 :=
  checked_bundle (m:=35) (d:=22) (J:=3) (z:=5) s3_b17_l8_k272_180.1 s3_b17_l8_k272_188.2 (by decide)
private theorem s3_b17_l8_k272_190 : OddCensus 1924145348608 85982766136 ∧ GridScore 10000000 1924145348608 13005680 :=
  checked_bundle (m:=34) (d:=21) (J:=3) (z:=5) s3_b17_l8_k272_177.1 s3_b17_l8_k272_189.2 (by decide)
private theorem s3_b17_l8_k272_191 : OddCensus 2061584302080 91511708348 ∧ GridScore 10000000 2061584302080 13037387 :=
  checked_bundle (m:=35) (d:=22) (J:=3) (z:=5) s3_b17_l8_k272_182.1 s3_b17_l8_k272_190.2 (by decide)
private theorem s3_b17_l8_k272_192 : OddCensus 2199023255552 95654981030 ∧ GridScore 10000000 2199023255552 13066387 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_179.1 s3_b17_l8_k272_191.2 (by decide)
private theorem s3_b17_l8_k272_193 : OddCensus 2473901162496 106448411433 ∧ GridScore 10000000 2473901162496 13120173 :=
  checked_bundle (m:=36) (d:=22) (J:=3) (z:=5) s3_b17_l8_k272_177.1 s3_b17_l8_k272_192.2 (by decide)
private theorem s3_b17_l8_k272_194 : OddCensus 2748779069440 123922100346 ∧ GridScore 10000000 2748779069440 13170265 :=
  checked_bundle (m:=34) (d:=21) (J:=3) (z:=5) s3_b17_l8_k272_181.1 s3_b17_l8_k272_193.2 (by decide)
private theorem s3_b17_l8_k272_195 : OddCensus 3023656976384 128117234273 ∧ GridScore 10000000 3023656976384 13212637 :=
  checked_bundle (m:=38) (d:=24) (J:=3) (z:=5) s3_b17_l8_k272_188.1 s3_b17_l8_k272_194.2 (by decide)
private theorem s3_b17_l8_k272_196 : OddCensus 3298534883328 135054095431 ∧ GridScore 10000000 3298534883328 13249859 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_185.1 s3_b17_l8_k272_195.2 (by decide)
private theorem s3_b17_l8_k272_197 : OddCensus 3573412790272 150841297376 ∧ GridScore 10000000 3573412790272 13285036 :=
  checked_bundle (m:=35) (d:=22) (J:=3) (z:=5) s3_b17_l8_k272_188.1 s3_b17_l8_k272_196.2 (by decide)
private theorem s3_b17_l8_k272_198 : OddCensus 3848290697216 162961704456 ∧ GridScore 10000000 3848290697216 13317611 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_186.1 s3_b17_l8_k272_197.2 (by decide)
private theorem s3_b17_l8_k272_199 : OddCensus 4123168604160 176327025658 ∧ GridScore 10000000 4123168604160 13348158 :=
  checked_bundle (m:=36) (d:=22) (J:=3) (z:=5) s3_b17_l8_k272_182.1 s3_b17_l8_k272_198.2 (by decide)
private theorem s3_b17_l8_k272_200 : OddCensus 4398046511104 186366294872 ∧ GridScore 10000000 4398046511104 13376408 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_187.1 s3_b17_l8_k272_199.2 (by decide)
private theorem s3_b17_l8_k272_201 : OddCensus 4947802324992 197178061808 ∧ GridScore 10000000 4947802324992 13426223 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_189.1 s3_b17_l8_k272_200.2 (by decide)
private theorem s3_b17_l8_k272_202 : OddCensus 5497558138880 225893288055 ∧ GridScore 10000000 5497558138880 13471879 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_190.1 s3_b17_l8_k272_201.2 (by decide)
private theorem s3_b17_l8_k272_203 : OddCensus 6047313952768 239562833737 ∧ GridScore 10000000 6047313952768 13511494 :=
  checked_bundle (m:=39) (d:=24) (J:=3) (z:=5) s3_b17_l8_k272_188.1 s3_b17_l8_k272_202.2 (by decide)
private theorem s3_b17_l8_k272_204 : OddCensus 6597069766656 248991554180 ∧ GridScore 10000000 6597069766656 13545806 :=
  checked_bundle (m:=39) (d:=24) (J:=3) (z:=5) s3_b17_l8_k272_189.1 s3_b17_l8_k272_203.2 (by decide)
private theorem s3_b17_l8_k272_205 : OddCensus 7146825580544 286333368186 ∧ GridScore 10000000 7146825580544 13579194 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_193.1 s3_b17_l8_k272_204.2 (by decide)
private theorem s3_b17_l8_k272_206 : OddCensus 7696581394432 323299365792 ∧ GridScore 10000000 7696581394432 13611506 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_194.1 s3_b17_l8_k272_205.2 (by decide)
private theorem s3_b17_l8_k272_207 : OddCensus 8246337208320 327989408443 ∧ GridScore 10000000 8246337208320 13639916 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_195.1 s3_b17_l8_k272_206.2 (by decide)
private theorem s3_b17_l8_k272_208 : OddCensus 8796093022208 347976625860 ∧ GridScore 10000000 8796093022208 13666290 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_195.1 s3_b17_l8_k272_207.2 (by decide)
private theorem s3_b17_l8_k272_209 : OddCensus 9895604649984 390687906380 ∧ GridScore 10000000 9895604649984 13715642 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_197.1 s3_b17_l8_k272_208.2 (by decide)
private theorem s3_b17_l8_k272_210 : OddCensus 10995116277760 442287839570 ∧ GridScore 10000000 10995116277760 13760338 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_198.1 s3_b17_l8_k272_209.2 (by decide)
private theorem s3_b17_l8_k272_211 : OddCensus 12094627905536 458848530828 ∧ GridScore 10000000 12094627905536 13798277 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_201.1 s3_b17_l8_k272_210.2 (by decide)
private theorem s3_b17_l8_k272_212 : OddCensus 13194139533312 487563757075 ∧ GridScore 10000000 13194139533312 13831871 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_202.1 s3_b17_l8_k272_211.2 (by decide)
private theorem s3_b17_l8_k272_213 : OddCensus 14293651161088 556453066590 ∧ GridScore 10000000 14293651161088 13864313 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_201.1 s3_b17_l8_k272_212.2 (by decide)
private theorem s3_b17_l8_k272_214 : OddCensus 15393162788864 605650418978 ∧ GridScore 10000000 15393162788864 13894579 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_202.1 s3_b17_l8_k272_213.2 (by decide)
private theorem s3_b17_l8_k272_215 : OddCensus 16492674416640 639307182077 ∧ GridScore 10000000 16492674416640 13922267 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_203.1 s3_b17_l8_k272_214.2 (by decide)
private theorem s3_b17_l8_k272_216 : OddCensus 17592186044416 678786708187 ∧ GridScore 10000000 17592186044416 13947991 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_203.1 s3_b17_l8_k272_215.2 (by decide)
private theorem s3_b17_l8_k272_217 : OddCensus 19791209299968 741103678677 ∧ GridScore 10000000 19791209299968 13994799 :=
  checked_bundle (m:=39) (d:=24) (J:=3) (z:=5) s3_b17_l8_k272_202.1 s3_b17_l8_k272_216.2 (by decide)
private theorem s3_b17_l8_k272_218 : OddCensus 21990232555520 840641622796 ∧ GridScore 10000000 21990232555520 14037275 :=
  checked_bundle (m:=39) (d:=24) (J:=3) (z:=5) s3_b17_l8_k272_203.1 s3_b17_l8_k272_217.2 (by decide)
private theorem s3_b17_l8_k272_219 : OddCensus 24189255811072 914028844420 ∧ GridScore 10000000 24189255811072 14075062 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_209.1 s3_b17_l8_k272_218.2 (by decide)
private theorem s3_b17_l8_k272_220 : OddCensus 26388279066624 959021652471 ∧ GridScore 10000000 26388279066624 14108101 :=
  checked_bundle (m:=41) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_202.1 s3_b17_l8_k272_219.2 (by decide)
private theorem s3_b17_l8_k272_221 : OddCensus 28587302322176 1090240515975 ∧ GridScore 10000000 28587302322176 14139883 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_209.1 s3_b17_l8_k272_220.2 (by decide)
private theorem s3_b17_l8_k272_222 : OddCensus 30786325577728 1113024703378 ∧ GridScore 10000000 30786325577728 14167694 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_211.1 s3_b17_l8_k272_221.2 (by decide)
private theorem s3_b17_l8_k272_223 : OddCensus 32985348833280 1206660610230 ∧ GridScore 10000000 32985348833280 14193824 :=
  checked_bundle (m:=39) (d:=24) (J:=3) (z:=5) s3_b17_l8_k272_208.1 s3_b17_l8_k272_222.2 (by decide)
private theorem s3_b17_l8_k272_224 : OddCensus 35184372088832 1318298879759 ∧ GridScore 10000000 35184372088832 14218803 :=
  checked_bundle (m:=37) (d:=23) (J:=3) (z:=5) s3_b17_l8_k272_211.1 s3_b17_l8_k272_223.2 (by decide)
private theorem s3_b17_l8_k272_225 : OddCensus 39582418599936 1390661826038 ∧ GridScore 10000000 39582418599936 14262720 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_214.1 s3_b17_l8_k272_224.2 (by decide)
private theorem s3_b17_l8_k272_226 : OddCensus 43980465111040 1594633349757 ∧ GridScore 10000000 43980465111040 14303007 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_216.1 s3_b17_l8_k272_225.2 (by decide)
private theorem s3_b17_l8_k272_227 : OddCensus 48378511622144 1683989355934 ∧ GridScore 10000000 48378511622144 14337816 :=
  checked_bundle (m:=42) (d:=26) (J:=3) (z:=5) s3_b17_l8_k272_213.1 s3_b17_l8_k272_226.2 (by decide)
private theorem s3_b17_l8_k272_228 : OddCensus 52776558133248 1733186708322 ∧ GridScore 10000000 52776558133248 14367671 :=
  checked_bundle (m:=42) (d:=26) (J:=3) (z:=5) s3_b17_l8_k272_214.1 s3_b17_l8_k272_227.2 (by decide)
private theorem s3_b17_l8_k272_229 : OddCensus 57174604644352 2091545955010 ∧ GridScore 10000000 57174604644352 14398156 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_219.1 s3_b17_l8_k272_228.2 (by decide)
private theorem s3_b17_l8_k272_230 : OddCensus 61572651155456 2219149074278 ∧ GridScore 10000000 61572651155456 14425880 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_219.1 s3_b17_l8_k272_229.2 (by decide)
private theorem s3_b17_l8_k272_231 : OddCensus 65970697666560 2267373997571 ∧ GridScore 10000000 65970697666560 14450430 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_220.1 s3_b17_l8_k272_230.2 (by decide)
private theorem s3_b17_l8_k272_232 : OddCensus 70368744177664 2529428095585 ∧ GridScore 10000000 70368744177664 14474394 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_221.1 s3_b17_l8_k272_231.2 (by decide)
private theorem s3_b17_l8_k272_233 : OddCensus 79164837199872 2683047517498 ∧ GridScore 10000000 79164837199872 14516759 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_222.1 s3_b17_l8_k272_232.2 (by decide)
private theorem s3_b17_l8_k272_234 : OddCensus 87960930222080 3106599259672 ∧ GridScore 10000000 87960930222080 14556002 :=
  checked_bundle (m:=43) (d:=27) (J:=3) (z:=5) s3_b17_l8_k272_225.1 s3_b17_l8_k272_233.2 (by decide)
private theorem s3_b17_l8_k272_235 : OddCensus 96757023244288 3310570783391 ∧ GridScore 10000000 96757023244288 14590218 :=
  checked_bundle (m:=43) (d:=27) (J:=3) (z:=5) s3_b17_l8_k272_226.1 s3_b17_l8_k272_234.2 (by decide)
private theorem s3_b17_l8_k272_236 : OddCensus 105553116266496 3368097282066 ∧ GridScore 10000000 105553116266496 14619227 :=
  checked_bundle (m:=42) (d:=26) (J:=3) (z:=5) s3_b17_l8_k272_222.1 s3_b17_l8_k272_235.2 (by decide)
private theorem s3_b17_l8_k272_237 : OddCensus 114349209288704 4035791461872 ∧ GridScore 10000000 114349209288704 14648639 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_227.1 s3_b17_l8_k272_236.2 (by decide)
private theorem s3_b17_l8_k272_238 : OddCensus 123145302310912 4169858811624 ∧ GridScore 10000000 123145302310912 14674687 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_227.1 s3_b17_l8_k272_237.2 (by decide)
private theorem s3_b17_l8_k272_239 : OddCensus 131941395333120 4349891398522 ∧ GridScore 10000000 131941395333120 14698236 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_228.1 s3_b17_l8_k272_238.2 (by decide)
private theorem s3_b17_l8_k272_240 : OddCensus 140737488355328 4793055224729 ∧ GridScore 10000000 140737488355328 14720941 :=
  checked_bundle (m:=43) (d:=27) (J:=3) (z:=5) s3_b17_l8_k272_230.1 s3_b17_l8_k272_239.2 (by decide)
private theorem s3_b17_l8_k272_241 : OddCensus 158329674399744 5066598223966 ∧ GridScore 10000000 158329674399744 14760942 :=
  checked_bundle (m:=42) (d:=26) (J:=3) (z:=5) s3_b17_l8_k272_227.1 s3_b17_l8_k272_240.2 (by decide)
private theorem s3_b17_l8_k272_242 : OddCensus 175921860444160 5679563721026 ∧ GridScore 10000000 175921860444160 14796814 :=
  checked_bundle (m:=42) (d:=26) (J:=3) (z:=5) s3_b17_l8_k272_228.1 s3_b17_l8_k272_241.2 (by decide)
private theorem s3_b17_l8_k272_243 : OddCensus 193514046488576 6422983267687 ∧ GridScore 10000000 193514046488576 14830006 :=
  checked_bundle (m:=44) (d:=27) (J:=3) (z:=5) s3_b17_l8_k272_226.1 s3_b17_l8_k272_242.2 (by decide)
private theorem s3_b17_l8_k272_244 : OddCensus 211106232532992 6512339273864 ∧ GridScore 10000000 211106232532992 14858051 :=
  checked_bundle (m:=44) (d:=27) (J:=3) (z:=5) s3_b17_l8_k272_227.1 s3_b17_l8_k272_243.2 (by decide)
private theorem s3_b17_l8_k272_245 : OddCensus 228698418577408 7603341397633 ∧ GridScore 10000000 228698418577408 14885757 :=
  checked_bundle (m:=42) (d:=26) (J:=3) (z:=5) s3_b17_l8_k272_232.1 s3_b17_l8_k272_244.2 (by decide)
private theorem s3_b17_l8_k272_246 : OddCensus 246290604621824 8279077579529 ∧ GridScore 10000000 246290604621824 14911615 :=
  checked_bundle (m:=40) (d:=25) (J:=3) (z:=5) s3_b17_l8_k272_235.1 s3_b17_l8_k272_245.2 (by decide)
private theorem s3_b17_l8_k272_247 : OddCensus 263882790666240 8320728964218 ∧ GridScore 10000000 263882790666240 14934138 :=
  checked_bundle (m:=42) (d:=26) (J:=3) (z:=5) s3_b17_l8_k272_233.1 s3_b17_l8_k272_246.2 (by decide)
private theorem s3_b17_l8_k272_248 : OddCensus 281474976710656 9296516621134 ∧ GridScore 10000000 281474976710656 14956157 :=
  checked_bundle (m:=43) (d:=27) (J:=3) (z:=5) s3_b17_l8_k272_238.1 s3_b17_l8_k272_247.2 (by decide)
private theorem s3_b17_l8_k272_249 : OddCensus 316659348799488 9940867525631 ∧ GridScore 10000000 316659348799488 14995399 :=
  checked_bundle (m:=43) (d:=27) (J:=3) (z:=5) s3_b17_l8_k272_240.1 s3_b17_l8_k272_248.2 (by decide)
private theorem s3_b17_l8_k272_250 : OddCensus 351843720888320 11072379241685 ∧ GridScore 10000000 351843720888320 15030366 :=
  checked_bundle (m:=43) (d:=27) (J:=3) (z:=5) s3_b17_l8_k272_241.1 s3_b17_l8_k272_249.2 (by decide)
private theorem s3_b17_l8_k272_251 : OddCensus 387028092977152 11763290175096 ∧ GridScore 10000000 387028092977152 15060760 :=
  checked_bundle (m:=45) (d:=28) (J:=3) (z:=5) s3_b17_l8_k272_239.1 s3_b17_l8_k272_250.2 (by decide)
private theorem s3_b17_l8_k272_252 : OddCensus 422212465065984 12206454001303 ∧ GridScore 10000000 422212465065984 15087043 :=
  checked_bundle (m:=45) (d:=28) (J:=3) (z:=5) s3_b17_l8_k272_240.1 s3_b17_l8_k272_251.2 (by decide)
private theorem s3_b17_l8_k272_253 : OddCensus 457396837154816 14234057725217 ∧ GridScore 10000000 457396837154816 15112977 :=
  checked_bundle (m:=43) (d:=27) (J:=3) (z:=5) s3_b17_l8_k272_244.1 s3_b17_l8_k272_252.2 (by decide)
private theorem s3_b17_l8_k272_254 : OddCensus 492581209243648 15778192972734 ∧ GridScore 10000000 492581209243648 15137617 :=
  checked_bundle (m:=42) (d:=26) (J:=3) (z:=5) s3_b17_l8_k272_241.1 s3_b17_l8_k272_253.2 (by decide)
private theorem s3_b17_l8_k272_255 : OddCensus 527765581332480 16341961117406 ∧ GridScore 10000000 527765581332480 15159735 :=
  checked_bundle (m:=42) (d:=26) (J:=3) (z:=5) s3_b17_l8_k272_241.1 s3_b17_l8_k272_254.2 (by decide)
private theorem s3_b17_l8_k272_256 : OddCensus 562949953421312 17543081432548 ∧ GridScore 10000000 562949953421312 15180511 :=
  checked_bundle (m:=45) (d:=28) (J:=3) (z:=5) s3_b17_l8_k272_243.1 s3_b17_l8_k272_255.2 (by decide)
private theorem s3_b17_l8_k272_257 : OddCensus 633318697598976 19278104978519 ∧ GridScore 10000000 633318697598976 15218561 :=
  checked_bundle (m:=44) (d:=27) (J:=3) (z:=5) s3_b17_l8_k272_240.1 s3_b17_l8_k272_256.2 (by decide)
private theorem s3_b17_l8_k272_258 : OddCensus 703687441776640 21734079180008 ∧ GridScore 10000000 703687441776640 15252879 :=
  checked_bundle (m:=42) (d:=26) (J:=3) (z:=5) s3_b17_l8_k272_244.1 s3_b17_l8_k272_257.2 (by decide)
private theorem s3_b17_l8_k272_259 : OddCensus 774056185954304 23033650622140 ∧ GridScore 10000000 774056185954304 15282637 :=
  checked_bundle (m:=46) (d:=29) (J:=3) (z:=5) s3_b17_l8_k272_251.1 s3_b17_l8_k272_258.2 (by decide)
private theorem s3_b17_l8_k272_260 : OddCensus 844424930131968 23476814448347 ∧ GridScore 10000000 844424930131968 15307912 :=
  checked_bundle (m:=46) (d:=29) (J:=3) (z:=5) s3_b17_l8_k272_252.1 s3_b17_l8_k272_259.2 (by decide)
private theorem s3_b17_l8_k272_261 : OddCensus 914793674309632 27628736412617 ∧ GridScore 10000000 914793674309632 15333081 :=
  checked_bundle (m:=43) (d:=27) (J:=3) (z:=5) s3_b17_l8_k272_252.1 s3_b17_l8_k272_260.2 (by decide)
private theorem s3_b17_l8_k272_262 : OddCensus 985162418487296 29605876183120 ∧ GridScore 10000000 985162418487296 15356198 :=
  checked_bundle (m:=45) (d:=28) (J:=3) (z:=5) s3_b17_l8_k272_250.1 s3_b17_l8_k272_261.2 (by decide)
private theorem s3_b17_l8_k272_263 : OddCensus 1055531162664960 32420827169179 ∧ GridScore 10000000 1055531162664960 15378138 :=
  checked_bundle (m:=44) (d:=27) (J:=3) (z:=5) s3_b17_l8_k272_246.1 s3_b17_l8_k272_262.2 (by decide)
private theorem s3_b17_l8_k272_264 : OddCensus 1125899906842624 33907691010360 ∧ GridScore 10000000 1125899906842624 15398216 :=
  checked_bundle (m:=45) (d:=28) (J:=3) (z:=5) s3_b17_l8_k272_251.1 s3_b17_l8_k272_263.2 (by decide)
private theorem s3_b17_l8_k272_265 : OddCensus 1266637395197952 34446650331025 ∧ GridScore 10000000 1266637395197952 15432211 :=
  checked_bundle (m:=45) (d:=28) (J:=3) (z:=5) s3_b17_l8_k272_252.1 s3_b17_l8_k272_264.2 (by decide)
private theorem s3_b17_l8_k272_266 : OddCensus 1407374883553280 41725088690743 ∧ GridScore 10000000 1407374883553280 15465153 :=
  checked_bundle (m:=45) (d:=28) (J:=3) (z:=5) s3_b17_l8_k272_254.1 s3_b17_l8_k272_265.2 (by decide)
private theorem s3_b17_l8_k272_267 : OddCensus 1548112371908608 43597059815130 ∧ GridScore 10000000 1548112371908608 15493315 :=
  checked_bundle (m:=47) (d:=29) (J:=3) (z:=5) s3_b17_l8_k272_251.1 s3_b17_l8_k272_266.2 (by decide)
private theorem s3_b17_l8_k272_268 : OddCensus 1688849860263936 44040223641337 ∧ GridScore 10000000 1688849860263936 15517022 :=
  checked_bundle (m:=47) (d:=29) (J:=3) (z:=5) s3_b17_l8_k272_252.1 s3_b17_l8_k272_267.2 (by decide)
private theorem s3_b17_l8_k272_269 : OddCensus 1829587348619264 52638399473102 ∧ GridScore 10000000 1829587348619264 15540998 :=
  checked_bundle (m:=45) (d:=28) (J:=3) (z:=5) s3_b17_l8_k272_257.1 s3_b17_l8_k272_268.2 (by decide)
private theorem s3_b17_l8_k272_270 : OddCensus 1970324836974592 57781777300730 ∧ GridScore 10000000 1970324836974592 15563557 :=
  checked_bundle (m:=46) (d:=29) (J:=3) (z:=5) s3_b17_l8_k272_262.1 s3_b17_l8_k272_269.2 (by decide)
private theorem s3_b17_l8_k272_271 : OddCensus 2111062325329920 58801073062878 ∧ GridScore 10000000 2111062325329920 15583453 :=
  checked_bundle (m:=45) (d:=28) (J:=3) (z:=5) s3_b17_l8_k272_258.1 s3_b17_l8_k272_270.2 (by decide)
private theorem s3_b17_l8_k272_272 : OddCensus 2251799813685248 63807343893297 ∧ GridScore 10000000 2251799813685248 15602344 :=
  checked_bundle (m:=45) (d:=28) (J:=3) (z:=5) s3_b17_l8_k272_259.1 s3_b17_l8_k272_271.2 (by decide)
private theorem s3_b17_l8_k272_273 : OddCensus 2533274790395904 67957207107791 ∧ GridScore 10000000 2533274790395904 15635877 :=
  checked_bundle (m:=45) (d:=28) (J:=3) (z:=5) s3_b17_l8_k272_260.1 s3_b17_l8_k272_272.2 (by decide)
private theorem s3_b17_l8_k272_274 : OddCensus 2814749767106560 80755806547751 ∧ GridScore 10000000 2814749767106560 15667756 :=
  checked_bundle (m:=43) (d:=27) (J:=3) (z:=5) s3_b17_l8_k272_265.1 s3_b17_l8_k272_273.2 (by decide)
private theorem s3_b17_l8_k272_275 : OddCensus 3096224743817216 83251733401277 ∧ GridScore 10000000 3096224743817216 15694645 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_265.1 s3_b17_l8_k272_274.2 (by decide)
private theorem s3_b17_l8_k272_276 : OddCensus 3377699720527872 83251733401277 ∧ GridScore 10000000 3377699720527872 15717052 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_265.1 s3_b17_l8_k272_275.2 (by decide)
private theorem s3_b17_l8_k272_277 : OddCensus 3659174697238528 101071443825733 ∧ GridScore 10000000 3659174697238528 15740070 :=
  checked_bundle (m:=45) (d:=28) (J:=3) (z:=5) s3_b17_l8_k272_265.1 s3_b17_l8_k272_276.2 (by decide)
private theorem s3_b17_l8_k272_278 : OddCensus 3940649673949184 109190300283205 ∧ GridScore 10000000 3940649673949184 15761385 :=
  checked_bundle (m:=47) (d:=29) (J:=3) (z:=5) s3_b17_l8_k272_262.1 s3_b17_l8_k272_277.2 (by decide)
private theorem s3_b17_l8_k272_279 : OddCensus 4222124650659840 115152875298098 ∧ GridScore 10000000 4222124650659840 15780867 :=
  checked_bundle (m:=46) (d:=29) (J:=3) (z:=5) s3_b17_l8_k272_271.1 s3_b17_l8_k272_278.2 (by decide)
private theorem s3_b17_l8_k272_280 : OddCensus 4503599627370496 117247848246715 ∧ GridScore 10000000 4503599627370496 15798224 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_268.1 s3_b17_l8_k272_279.2 (by decide)
private theorem s3_b17_l8_k272_281 : OddCensus 5066549580791808 129947959251127 ∧ GridScore 10000000 5066549580791808 15830285 :=
  checked_bundle (m:=47) (d:=29) (J:=3) (z:=5) s3_b17_l8_k272_265.1 s3_b17_l8_k272_280.2 (by decide)
private theorem s3_b17_l8_k272_282 : OddCensus 5629499534213120 153143282430862 ∧ GridScore 10000000 5629499534213120 15860512 :=
  checked_bundle (m:=47) (d:=29) (J:=3) (z:=5) s3_b17_l8_k272_266.1 s3_b17_l8_k272_281.2 (by decide)
private theorem s3_b17_l8_k272_283 : OddCensus 6192449487634432 165567373248295 ∧ GridScore 10000000 6192449487634432 15887249 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_273.1 s3_b17_l8_k272_282.2 (by decide)
private theorem s3_b17_l8_k272_284 : OddCensus 6755399441055744 165567373248295 ∧ GridScore 10000000 6755399441055744 15909530 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_273.1 s3_b17_l8_k272_283.2 (by decide)
private theorem s3_b17_l8_k272_285 : OddCensus 7318349394477056 195890362853255 ∧ GridScore 10000000 7318349394477056 15931836 :=
  checked_bundle (m:=47) (d:=29) (J:=3) (z:=5) s3_b17_l8_k272_269.1 s3_b17_l8_k272_284.2 (by decide)
private theorem s3_b17_l8_k272_286 : OddCensus 7881299347898368 205264441076907 ∧ GridScore 10000000 7881299347898368 15951871 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_275.1 s3_b17_l8_k272_285.2 (by decide)
private theorem s3_b17_l8_k272_287 : OddCensus 8444249301319680 217969921263048 ∧ GridScore 10000000 8444249301319680 15970309 :=
  checked_bundle (m:=47) (d:=29) (J:=3) (z:=5) s3_b17_l8_k272_271.1 s3_b17_l8_k272_286.2 (by decide)
private theorem s3_b17_l8_k272_288 : OddCensus 9007199254740992 229038909842393 ∧ GridScore 10000000 9007199254740992 15987262 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_276.1 s3_b17_l8_k272_287.2 (by decide)
private theorem s3_b17_l8_k272_289 : OddCensus 10133099161583616 255605549493961 ∧ GridScore 10000000 10133099161583616 16018794 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_278.1 s3_b17_l8_k272_288.2 (by decide)
private theorem s3_b17_l8_k272_290 : OddCensus 11258999068426240 285970666043980 ∧ GridScore 10000000 11258999068426240 16047016 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_279.1 s3_b17_l8_k272_289.2 (by decide)
private theorem s3_b17_l8_k272_291 : OddCensus 12384898975268864 311164815459867 ∧ GridScore 10000000 12384898975268864 16072141 :=
  checked_bundle (m:=50) (d:=31) (J:=3) (z:=5) s3_b17_l8_k272_277.1 s3_b17_l8_k272_290.2 (by decide)
private theorem s3_b17_l8_k272_292 : OddCensus 13510798882111488 319283671917339 ∧ GridScore 10000000 13510798882111488 16093625 :=
  checked_bundle (m:=50) (d:=31) (J:=3) (z:=5) s3_b17_l8_k272_278.1 s3_b17_l8_k272_291.2 (by decide)
private theorem s3_b17_l8_k272_293 : OddCensus 14636698788954112 372766156246996 ∧ GridScore 10000000 14636698788954112 16114849 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_282.1 s3_b17_l8_k272_292.2 (by decide)
private theorem s3_b17_l8_k272_294 : OddCensus 15762598695796736 408964715829915 ∧ GridScore 10000000 15762598695796736 16134807 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_283.1 s3_b17_l8_k272_293.2 (by decide)
private theorem s3_b17_l8_k272_295 : OddCensus 16888498602639360 409592788599555 ∧ GridScore 10000000 16888498602639360 16152131 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_283.1 s3_b17_l8_k272_294.2 (by decide)
private theorem s3_b17_l8_k272_296 : OddCensus 18014398509481984 433995330134681 ∧ GridScore 10000000 18014398509481984 16168193 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_284.1 s3_b17_l8_k272_295.2 (by decide)
private theorem s3_b17_l8_k272_297 : OddCensus 20266198323167232 498094939498419 ∧ GridScore 10000000 20266198323167232 16198916 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_286.1 s3_b17_l8_k272_296.2 (by decide)
private theorem s3_b17_l8_k272_298 : OddCensus 22517998136852480 558977429985172 ∧ GridScore 10000000 22517998136852480 16226498 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_287.1 s3_b17_l8_k272_297.2 (by decide)
private theorem s3_b17_l8_k272_299 : OddCensus 24769797950537728 607649459943354 ∧ GridScore 10000000 24769797950537728 16251030 :=
  checked_bundle (m:=51) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_290.1 s3_b17_l8_k272_298.2 (by decide)
private theorem s3_b17_l8_k272_300 : OddCensus 27021597764222976 607649459943354 ∧ GridScore 10000000 27021597764222976 16271474 :=
  checked_bundle (m:=51) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_290.1 s3_b17_l8_k272_299.2 (by decide)
private theorem s3_b17_l8_k272_301 : OddCensus 29273397577908224 724588340906608 ∧ GridScore 10000000 29273397577908224 16292102 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_290.1 s3_b17_l8_k272_300.2 (by decide)
private theorem s3_b17_l8_k272_302 : OddCensus 31525197391593472 754272338927728 ∧ GridScore 10000000 31525197391593472 16310507 :=
  checked_bundle (m:=50) (d:=31) (J:=3) (z:=5) s3_b17_l8_k272_288.1 s3_b17_l8_k272_301.2 (by decide)
private theorem s3_b17_l8_k272_303 : OddCensus 33776997205278720 799215646162387 ∧ GridScore 10000000 33776997205278720 16327409 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_291.1 s3_b17_l8_k272_302.2 (by decide)
private theorem s3_b17_l8_k272_304 : OddCensus 36028797018963968 855511512920471 ∧ GridScore 10000000 36028797018963968 16343240 :=
  checked_bundle (m:=48) (d:=30) (J:=3) (z:=5) s3_b17_l8_k272_292.1 s3_b17_l8_k272_303.2 (by decide)
private theorem s3_b17_l8_k272_305 : OddCensus 40532396646334464 916250780946382 ∧ GridScore 10000000 40532396646334464 16371497 :=
  checked_bundle (m:=50) (d:=31) (J:=3) (z:=5) s3_b17_l8_k272_290.1 s3_b17_l8_k272_304.2 (by decide)
private theorem s3_b17_l8_k272_306 : OddCensus 45035996273704960 1046491616179336 ∧ GridScore 10000000 45035996273704960 16397316 :=
  checked_bundle (m:=50) (d:=31) (J:=3) (z:=5) s3_b17_l8_k272_291.1 s3_b17_l8_k272_305.2 (by decide)
private theorem s3_b17_l8_k272_307 : OddCensus 49539595901075456 1185621037450382 ∧ GridScore 10000000 49539595901075456 16421249 :=
  checked_bundle (m:=52) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_290.1 s3_b17_l8_k272_306.2 (by decide)
private theorem s3_b17_l8_k272_308 : OddCensus 54043195528445952 1185621037450382 ∧ GridScore 10000000 54043195528445952 16441193 :=
  checked_bundle (m:=52) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_290.1 s3_b17_l8_k272_307.2 (by decide)
private theorem s3_b17_l8_k272_309 : OddCensus 58546795155816448 1355012960953158 ∧ GridScore 10000000 58546795155816448 16460480 :=
  checked_bundle (m:=50) (d:=31) (J:=3) (z:=5) s3_b17_l8_k272_295.1 s3_b17_l8_k272_308.2 (by decide)
private theorem s3_b17_l8_k272_310 : OddCensus 63050394783186944 1411846444691789 ∧ GridScore 10000000 63050394783186944 16477705 :=
  checked_bundle (m:=51) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_300.1 s3_b17_l8_k272_309.2 (by decide)
private theorem s3_b17_l8_k272_311 : OddCensus 67553994410557440 1548561797669089 ∧ GridScore 10000000 67553994410557440 16494079 :=
  checked_bundle (m:=50) (d:=31) (J:=3) (z:=5) s3_b17_l8_k272_297.1 s3_b17_l8_k272_310.2 (by decide)
private theorem s3_b17_l8_k272_312 : OddCensus 72057594037927936 1653608483486156 ∧ GridScore 10000000 72057594037927936 16509378 :=
  checked_bundle (m:=50) (d:=31) (J:=3) (z:=5) s3_b17_l8_k272_297.1 s3_b17_l8_k272_311.2 (by decide)
private theorem s3_b17_l8_k272_313 : OddCensus 81064793292668928 1764252027860509 ∧ GridScore 10000000 81064793292668928 16536583 :=
  checked_bundle (m:=51) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_303.1 s3_b17_l8_k272_312.2 (by decide)
private theorem s3_b17_l8_k272_314 : OddCensus 90071992547409920 2042126559594191 ∧ GridScore 10000000 90071992547409920 16561775 :=
  checked_bundle (m:=51) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_305.1 s3_b17_l8_k272_313.2 (by decide)
private theorem s3_b17_l8_k272_315 : OddCensus 99079191802150912 2142111146245192 ∧ GridScore 10000000 99079191802150912 16583396 :=
  checked_bundle (m:=53) (d:=33) (J:=3) (z:=5) s3_b17_l8_k272_302.1 s3_b17_l8_k272_314.2 (by decide)
private theorem s3_b17_l8_k272_316 : OddCensus 108086391056891904 2187054453479851 ∧ GridScore 10000000 108086391056891904 16601791 :=
  checked_bundle (m:=53) (d:=33) (J:=3) (z:=5) s3_b17_l8_k272_303.1 s3_b17_l8_k272_315.2 (by decide)
private theorem s3_b17_l8_k272_317 : OddCensus 117093590311632896 2633175609997565 ∧ GridScore 10000000 117093590311632896 16620531 :=
  checked_bundle (m:=51) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_307.1 s3_b17_l8_k272_316.2 (by decide)
private theorem s3_b17_l8_k272_318 : OddCensus 126100789566373888 2789890179894888 ∧ GridScore 10000000 126100789566373888 16637550 :=
  checked_bundle (m:=51) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_308.1 s3_b17_l8_k272_317.2 (by decide)
private theorem s3_b17_l8_k272_319 : OddCensus 135107988821114880 2963406930450028 ∧ GridScore 10000000 135107988821114880 16653217 :=
  checked_bundle (m:=51) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_309.1 s3_b17_l8_k272_318.2 (by decide)
private theorem s3_b17_l8_k272_320 : OddCensus 144115188075855872 3128249827155532 ∧ GridScore 10000000 144115188075855872 16667689 :=
  checked_bundle (m:=53) (d:=33) (J:=3) (z:=5) s3_b17_l8_k272_306.1 s3_b17_l8_k272_319.2 (by decide)
private theorem s3_b17_l8_k272_321 : OddCensus 162129586585337856 3478634561065333 ∧ GridScore 10000000 162129586585337856 16694509 :=
  checked_bundle (m:=51) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_311.1 s3_b17_l8_k272_320.2 (by decide)
private theorem s3_b17_l8_k272_322 : OddCensus 180143985094819840 4011878758103763 ∧ GridScore 10000000 180143985094819840 16719254 :=
  checked_bundle (m:=51) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_313.1 s3_b17_l8_k272_321.2 (by decide)
private theorem s3_b17_l8_k272_323 : OddCensus 198158383604301824 4187524059326717 ∧ GridScore 10000000 198158383604301824 16740387 :=
  checked_bundle (m:=53) (d:=33) (J:=3) (z:=5) s3_b17_l8_k272_310.1 s3_b17_l8_k272_322.2 (by decide)
private theorem s3_b17_l8_k272_324 : OddCensus 216172782113783808 4309540085003261 ∧ GridScore 10000000 216172782113783808 16758511 :=
  checked_bundle (m:=54) (d:=34) (J:=3) (z:=5) s3_b17_l8_k272_316.1 s3_b17_l8_k272_323.2 (by decide)
private theorem s3_b17_l8_k272_325 : OddCensus 234187180623265792 5033095464287194 ∧ GridScore 10000000 234187180623265792 16776421 :=
  checked_bundle (m:=51) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_315.1 s3_b17_l8_k272_324.2 (by decide)
private theorem s3_b17_l8_k272_326 : OddCensus 252201579132747776 5233849046154169 ∧ GridScore 10000000 252201579132747776 16792385 :=
  checked_bundle (m:=53) (d:=33) (J:=3) (z:=5) s3_b17_l8_k272_313.1 s3_b17_l8_k272_325.2 (by decide)
private theorem s3_b17_l8_k272_327 : OddCensus 270215977642229760 5849963548991305 ∧ GridScore 10000000 270215977642229760 16807849 :=
  checked_bundle (m:=51) (d:=32) (J:=3) (z:=5) s3_b17_l8_k272_317.1 s3_b17_l8_k272_326.2 (by decide)
private theorem s3_b17_l8_k272_328 : OddCensus 288230376151711744 6147135377735143 ∧ GridScore 10000000 288230376151711744 16822068 :=
  checked_bundle (m:=54) (d:=34) (J:=3) (z:=5) s3_b17_l8_k272_319.1 s3_b17_l8_k272_327.2 (by decide)
private theorem s3_b17_l8_k272_329 : OddCensus 324259173170675712 6350570875432243 ∧ GridScore 10000000 324259173170675712 16846550 :=
  checked_bundle (m:=53) (d:=33) (J:=3) (z:=5) s3_b17_l8_k272_316.1 s3_b17_l8_k272_328.2 (by decide)
private theorem s3_b17_l8_k272_330 : OddCensus 360287970189639680 7490611435608689 ∧ GridScore 10000000 360287970189639680 16869651 :=
  checked_bundle (m:=53) (d:=33) (J:=3) (z:=5) s3_b17_l8_k272_317.1 s3_b17_l8_k272_329.2 (by decide)
private theorem s3_b17_l8_k272_331 : OddCensus 396316767208603648 8098925341539386 ∧ GridScore 10000000 396316767208603648 16890087 :=
  checked_bundle (m:=55) (d:=34) (J:=3) (z:=5) s3_b17_l8_k272_315.1 s3_b17_l8_k272_330.2 (by decide)
private theorem s3_b17_l8_k272_332 : OddCensus 432345564227567616 8143868648774045 ∧ GridScore 10000000 432345564227567616 16907212 :=
  checked_bundle (m:=55) (d:=34) (J:=3) (z:=5) s3_b17_l8_k272_316.1 s3_b17_l8_k272_331.2 (by decide)
private theorem s3_b17_l8_k272_333 : OddCensus 468374361246531584 9723909193993921 ∧ GridScore 10000000 468374361246531584 16924513 :=
  checked_bundle (m:=53) (d:=33) (J:=3) (z:=5) s3_b17_l8_k272_321.1 s3_b17_l8_k272_332.2 (by decide)
private theorem s3_b17_l8_k272_334 : OddCensus 504403158265495552 10339309543095719 ∧ GridScore 10000000 504403158265495552 16940281 :=
  checked_bundle (m:=54) (d:=34) (J:=3) (z:=5) s3_b17_l8_k272_325.1 s3_b17_l8_k272_333.2 (by decide)
private theorem s3_b17_l8_k272_335 : OddCensus 540431955284459520 10951072794691083 ∧ GridScore 10000000 540431955284459520 16954755 :=
  checked_bundle (m:=53) (d:=33) (J:=3) (z:=5) s3_b17_l8_k272_322.1 s3_b17_l8_k272_334.2 (by decide)
private theorem s3_b17_l8_k272_336 : OddCensus 576460752303423488 11644992198349815 ∧ GridScore 10000000 576460752303423488 16968223 :=
  checked_bundle (m:=53) (d:=33) (J:=3) (z:=5) s3_b17_l8_k272_322.1 s3_b17_l8_k272_335.2 (by decide)
private theorem s3_b17_l8_k272_337 : OddCensus 648518346341351424 12636572928908045 ∧ GridScore 10000000 648518346341351424 16992580 :=
  checked_bundle (m:=53) (d:=33) (J:=3) (z:=5) s3_b17_l8_k272_324.1 s3_b17_l8_k272_336.2 (by decide)
private theorem s3_b17_l8_k272_338 : OddCensus 720575940379279360 14409534632561457 ∧ GridScore 10000000 720575940379279360 17014800 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_326.1 s3_b17_l8_k272_337.2 (by decide)
private theorem s3_b17_l8_k272_339 : OddCensus 792633534417207296 15322820964142431 ∧ GridScore 10000000 792633534417207296 17034132 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_328.1 s3_b17_l8_k272_338.2 (by decide)
private theorem s3_b17_l8_k272_340 : OddCensus 864691128455135232 15526256461839531 ∧ GridScore 10000000 864691128455135232 17050456 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_329.1 s3_b17_l8_k272_339.2 (by decide)
private theorem s3_b17_l8_k272_341 : OddCensus 936748722493063168 18822630181401086 ∧ GridScore 10000000 936748722493063168 17067201 :=
  checked_bundle (m:=53) (d:=33) (J:=3) (z:=5) s3_b17_l8_k272_329.1 s3_b17_l8_k272_340.2 (by decide)
private theorem s3_b17_l8_k272_342 : OddCensus 1008806316530991104 19535039544948151 ∧ GridScore 10000000 1008806316530991104 17082097 :=
  checked_bundle (m:=53) (d:=33) (J:=3) (z:=5) s3_b17_l8_k272_329.1 s3_b17_l8_k272_341.2 (by decide)
private theorem s3_b17_l8_k272_343 : OddCensus 1080863910568919040 20951737700712769 ∧ GridScore 10000000 1080863910568919040 17095943 :=
  checked_bundle (m:=54) (d:=34) (J:=3) (z:=5) s3_b17_l8_k272_334.1 s3_b17_l8_k272_342.2 (by decide)
private theorem s3_b17_l8_k272_344 : OddCensus 1152921504606846976 21907397028384977 ∧ GridScore 10000000 1152921504606846976 17108611 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_332.1 s3_b17_l8_k272_343.2 (by decide)
private theorem s3_b17_l8_k272_345 : OddCensus 1297036692682702848 24221013461314825 ∧ GridScore 10000000 1297036692682702848 17131954 :=
  checked_bundle (m:=55) (d:=34) (J:=3) (z:=5) s3_b17_l8_k272_329.1 s3_b17_l8_k272_344.2 (by decide)
private theorem s3_b17_l8_k272_346 : OddCensus 1441151880758558720 28339461119138368 ∧ GridScore 10000000 1441151880758558720 17153804 :=
  checked_bundle (m:=55) (d:=34) (J:=3) (z:=5) s3_b17_l8_k272_330.1 s3_b17_l8_k272_345.2 (by decide)
private theorem s3_b17_l8_k272_347 : OddCensus 1585267068834414592 29544473368755391 ∧ GridScore 10000000 1585267068834414592 17172441 :=
  checked_bundle (m:=57) (d:=36) (J:=3) (z:=5) s3_b17_l8_k272_340.1 s3_b17_l8_k272_346.2 (by decide)
private theorem s3_b17_l8_k272_348 : OddCensus 1729382256910270464 30987944101722621 ∧ GridScore 10000000 1729382256910270464 17188731 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_337.1 s3_b17_l8_k272_347.2 (by decide)
private theorem s3_b17_l8_k272_349 : OddCensus 1873497444986126336 36529573072817794 ∧ GridScore 10000000 1873497444986126336 17204980 :=
  checked_bundle (m:=55) (d:=34) (J:=3) (z:=5) s3_b17_l8_k272_333.1 s3_b17_l8_k272_348.2 (by decide)
private theorem s3_b17_l8_k272_350 : OddCensus 2017612633061982208 37348748598579677 ∧ GridScore 10000000 2017612633061982208 17219220 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_338.1 s3_b17_l8_k272_349.2 (by decide)
private theorem s3_b17_l8_k272_351 : OddCensus 2161727821137838080 40123380519566689 ∧ GridScore 10000000 2161727821137838080 17232478 :=
  checked_bundle (m:=55) (d:=34) (J:=3) (z:=5) s3_b17_l8_k272_334.1 s3_b17_l8_k272_350.2 (by decide)
private theorem s3_b17_l8_k272_352 : OddCensus 2305843009213693952 42931655929218333 ∧ GridScore 10000000 2305843009213693952 17244891 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_340.1 s3_b17_l8_k272_351.2 (by decide)
private theorem s3_b17_l8_k272_353 : OddCensus 2594073385365405696 46349686940622950 ∧ GridScore 10000000 2594073385365405696 17267226 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_341.1 s3_b17_l8_k272_352.2 (by decide)
private theorem s3_b17_l8_k272_354 : OddCensus 2882303761517117440 51649939097373659 ∧ GridScore 10000000 2882303761517117440 17287137 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_342.1 s3_b17_l8_k272_353.2 (by decide)
private theorem s3_b17_l8_k272_355 : OddCensus 3170534137668829184 54993511808368917 ∧ GridScore 10000000 3170534137668829184 17304483 :=
  checked_bundle (m:=58) (d:=36) (J:=3) (z:=5) s3_b17_l8_k272_340.1 s3_b17_l8_k272_354.2 (by decide)
private theorem s3_b17_l8_k272_356 : OddCensus 3458764513820540928 58289885527930472 ∧ GridScore 10000000 3458764513820540928 17319804 :=
  checked_bundle (m:=58) (d:=36) (J:=3) (z:=5) s3_b17_l8_k272_341.1 s3_b17_l8_k272_355.2 (by decide)
private theorem s3_b17_l8_k272_357 : OddCensus 3746994889972252672 69630046257971164 ∧ GridScore 10000000 3746994889972252672 17335290 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_346.1 s3_b17_l8_k272_356.2 (by decide)
private theorem s3_b17_l8_k272_358 : OddCensus 4035225266123964416 74096231759331746 ∧ GridScore 10000000 4035225266123964416 17349415 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_346.1 s3_b17_l8_k272_357.2 (by decide)
private theorem s3_b17_l8_k272_359 : OddCensus 4323455642275676160 75422901300791831 ∧ GridScore 10000000 4323455642275676160 17361876 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_347.1 s3_b17_l8_k272_358.2 (by decide)
private theorem s3_b17_l8_k272_360 : OddCensus 4611686018427387904 81454214826962705 ∧ GridScore 10000000 4611686018427387904 17373652 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_348.1 s3_b17_l8_k272_359.2 (by decide)
private theorem s3_b17_l8_k272_361 : OddCensus 5188146770730811392 91583686591261522 ∧ GridScore 10000000 5188146770730811392 17395718 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_349.1 s3_b17_l8_k272_360.2 (by decide)
private theorem s3_b17_l8_k272_362 : OddCensus 5764607523034234880 101456890411587631 ∧ GridScore 10000000 5764607523034234880 17415274 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_350.1 s3_b17_l8_k272_361.2 (by decide)
private theorem s3_b17_l8_k272_363 : OddCensus 6341068275337658368 107063013247718318 ∧ GridScore 10000000 6341068275337658368 17432159 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_353.1 s3_b17_l8_k272_362.2 (by decide)
private theorem s3_b17_l8_k272_364 : OddCensus 6917529027641081856 112363265404469027 ∧ GridScore 10000000 6917529027641081856 17446926 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_354.1 s3_b17_l8_k272_363.2 (by decide)
private theorem s3_b17_l8_k272_365 : OddCensus 7493989779944505344 134109452083196189 ∧ GridScore 10000000 7493989779944505344 17461840 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_354.1 s3_b17_l8_k272_364.2 (by decide)
private theorem s3_b17_l8_k272_366 : OddCensus 8070450532247928832 138791518885890154 ∧ GridScore 10000000 8070450532247928832 17475069 :=
  checked_bundle (m:=58) (d:=36) (J:=3) (z:=5) s3_b17_l8_k272_351.1 s3_b17_l8_k272_365.2 (by decide)
private theorem s3_b17_l8_k272_367 : OddCensus 8646911284551352320 146750367672441797 ∧ GridScore 10000000 8646911284551352320 17487192 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_355.1 s3_b17_l8_k272_366.2 (by decide)
private theorem s3_b17_l8_k272_368 : OddCensus 9223372036854775808 159100769686567578 ∧ GridScore 10000000 9223372036854775808 17498692 :=
  checked_bundle (m:=56) (d:=35) (J:=3) (z:=5) s3_b17_l8_k272_356.1 s3_b17_l8_k272_367.2 (by decide)
private theorem s3_b17_l8_k272_369 : OddCensus 10376293541461622784 170051705136961817 ∧ GridScore 10000000 10376293541461622784 17519178 :=
  checked_bundle (m:=58) (d:=36) (J:=3) (z:=5) s3_b17_l8_k272_354.1 s3_b17_l8_k272_368.2 (by decide)
private theorem s3_b17_l8_k272_370 : OddCensus 11529215046068469760 193128905521221768 ∧ GridScore 10000000 11529215046068469760 17537791 :=
  checked_bundle (m:=58) (d:=36) (J:=3) (z:=5) s3_b17_l8_k272_355.1 s3_b17_l8_k272_369.2 (by decide)
private theorem s3_b17_l8_k272_371 : OddCensus 12682136550675316736 213010339205452258 ∧ GridScore 10000000 12682136550675316736 17554588 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_361.1 s3_b17_l8_k272_370.2 (by decide)
private theorem s3_b17_l8_k272_372 : OddCensus 13835058055282163712 220638859183888921 ∧ GridScore 10000000 13835058055282163712 17569087 :=
  checked_bundle (m:=60) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_354.1 s3_b17_l8_k272_371.2 (by decide)
private theorem s3_b17_l8_k272_373 : OddCensus 14987979559889010688 251698880818713983 ∧ GridScore 10000000 14987979559889010688 17583082 :=
  checked_bundle (m:=58) (d:=36) (J:=3) (z:=5) s3_b17_l8_k272_358.1 s3_b17_l8_k272_372.2 (by decide)
private theorem s3_b17_l8_k272_374 : OddCensus 16140901064495857664 258846329015456738 ∧ GridScore 10000000 16140901064495857664 17595418 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_363.1 s3_b17_l8_k272_373.2 (by decide)
private theorem s3_b17_l8_k272_375 : OddCensus 17293822569102704640 278790491559609635 ∧ GridScore 10000000 17293822569102704640 17606933 :=
  checked_bundle (m:=58) (d:=36) (J:=3) (z:=5) s3_b17_l8_k272_360.1 s3_b17_l8_k272_374.2 (by decide)
private theorem s3_b17_l8_k272_376 : OddCensus 18446744073709551616 308653590997173145 ∧ GridScore 10000000 18446744073709551616 17618088 :=
  checked_bundle (m:=58) (d:=36) (J:=3) (z:=5) s3_b17_l8_k272_361.1 s3_b17_l8_k272_375.2 (by decide)
private theorem s3_b17_l8_k272_377 : OddCensus 20752587082923245568 328890346593727901 ∧ GridScore 10000000 20752587082923245568 17637899 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_367.1 s3_b17_l8_k272_376.2 (by decide)
private theorem s3_b17_l8_k272_378 : OddCensus 23058430092136939520 371597411761401366 ∧ GridScore 10000000 23058430092136939520 17655806 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_368.1 s3_b17_l8_k272_377.2 (by decide)
private theorem s3_b17_l8_k272_379 : OddCensus 25364273101350633472 395763220715651151 ∧ GridScore 10000000 25364273101350633472 17671410 :=
  checked_bundle (m:=61) (d:=38) (J:=3) (z:=5) s3_b17_l8_k272_365.1 s3_b17_l8_k272_378.2 (by decide)
private theorem s3_b17_l8_k272_380 : OddCensus 27670116110564327424 408404136304896759 ∧ GridScore 10000000 27670116110564327424 17684828 :=
  checked_bundle (m:=61) (d:=38) (J:=3) (z:=5) s3_b17_l8_k272_367.1 s3_b17_l8_k272_379.2 (by decide)
private theorem s3_b17_l8_k272_381 : OddCensus 29975959119778021376 486220307587381414 ∧ GridScore 10000000 29975959119778021376 17698345 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_371.1 s3_b17_l8_k272_380.2 (by decide)
private theorem s3_b17_l8_k272_382 : OddCensus 32281802128991715328 515775480020166576 ∧ GridScore 10000000 32281802128991715328 17710636 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_371.1 s3_b17_l8_k272_381.2 (by decide)
private theorem s3_b17_l8_k272_383 : OddCensus 34587645138205409280 524205490719365761 ∧ GridScore 10000000 34587645138205409280 17721462 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_372.1 s3_b17_l8_k272_382.2 (by decide)
private theorem s3_b17_l8_k272_384 : OddCensus 36893488147419103232 585609558469904211 ∧ GridScore 10000000 36893488147419103232 17732044 :=
  checked_bundle (m:=61) (d:=38) (J:=3) (z:=5) s3_b17_l8_k272_370.1 s3_b17_l8_k272_383.2 (by decide)
private theorem s3_b17_l8_k272_385 : OddCensus 41505174165846491136 643070449402181843 ∧ GridScore 10000000 41505174165846491136 17751412 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_375.1 s3_b17_l8_k272_384.2 (by decide)
private theorem s3_b17_l8_k272_386 : OddCensus 46116860184273879040 730913663784338827 ∧ GridScore 10000000 46116860184273879040 17769023 :=
  checked_bundle (m:=62) (d:=39) (J:=3) (z:=5) s3_b17_l8_k272_377.1 s3_b17_l8_k272_385.2 (by decide)
private theorem s3_b17_l8_k272_387 : OddCensus 50728546202701266944 773620728952012292 ∧ GridScore 10000000 50728546202701266944 17784274 :=
  checked_bundle (m:=62) (d:=39) (J:=3) (z:=5) s3_b17_l8_k272_378.1 s3_b17_l8_k272_386.2 (by decide)
private theorem s3_b17_l8_k272_388 : OddCensus 55340232221128654848 797786537906262077 ∧ GridScore 10000000 55340232221128654848 17797380 :=
  checked_bundle (m:=62) (d:=39) (J:=3) (z:=5) s3_b17_l8_k272_379.1 s3_b17_l8_k272_387.2 (by decide)
private theorem s3_b17_l8_k272_389 : OddCensus 59951918239556042752 941381666758746941 ∧ GridScore 10000000 59951918239556042752 17810466 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_379.1 s3_b17_l8_k272_388.2 (by decide)
private theorem s3_b17_l8_k272_390 : OddCensus 64563604257983430656 972539820633057147 ∧ GridScore 10000000 64563604257983430656 17822054 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_379.1 s3_b17_l8_k272_389.2 (by decide)
private theorem s3_b17_l8_k272_391 : OddCensus 69175290276410818560 1015537399375850439 ∧ GridScore 10000000 69175290276410818560 17832541 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_380.1 s3_b17_l8_k272_390.2 (by decide)
private theorem s3_b17_l8_k272_392 : OddCensus 73786976294838206464 1127240466505282150 ∧ GridScore 10000000 73786976294838206464 17842726 :=
  checked_bundle (m:=62) (d:=39) (J:=3) (z:=5) s3_b17_l8_k272_383.1 s3_b17_l8_k272_391.2 (by decide)
private theorem s3_b17_l8_k272_393 : OddCensus 83010348331692982272 1180724526613016037 ∧ GridScore 10000000 83010348331692982272 17860506 :=
  checked_bundle (m:=61) (d:=38) (J:=3) (z:=5) s3_b17_l8_k272_379.1 s3_b17_l8_k272_392.2 (by decide)
private theorem s3_b17_l8_k272_394 : OddCensus 92233720368547758080 1324192326518489126 ∧ GridScore 10000000 92233720368547758080 17876459 :=
  checked_bundle (m:=61) (d:=38) (J:=3) (z:=5) s3_b17_l8_k272_380.1 s3_b17_l8_k272_393.2 (by decide)
private theorem s3_b17_l8_k272_395 : OddCensus 101457092405402533888 1494199529071689592 ∧ GridScore 10000000 101457092405402533888 17891187 :=
  checked_bundle (m:=63) (d:=39) (J:=3) (z:=5) s3_b17_l8_k272_378.1 s3_b17_l8_k272_394.2 (by decide)
private theorem s3_b17_l8_k272_396 : OddCensus 110680464442257309696 1518365338025939377 ∧ GridScore 10000000 110680464442257309696 17903659 :=
  checked_bundle (m:=63) (d:=39) (J:=3) (z:=5) s3_b17_l8_k272_379.1 s3_b17_l8_k272_395.2 (by decide)
private theorem s3_b17_l8_k272_397 : OddCensus 119903836479112085504 1763051517315951540 ∧ GridScore 10000000 119903836479112085504 17915913 :=
  checked_bundle (m:=61) (d:=38) (J:=3) (z:=5) s3_b17_l8_k272_384.1 s3_b17_l8_k272_396.2 (by decide)
private theorem s3_b17_l8_k272_398 : OddCensus 129127208515966861312 1926372438066061762 ∧ GridScore 10000000 129127208515966861312 17927389 :=
  checked_bundle (m:=59) (d:=37) (J:=3) (z:=5) s3_b17_l8_k272_387.1 s3_b17_l8_k272_397.2 (by decide)
private theorem s3_b17_l8_k272_399 : OddCensus 138350580552821637120 1951339292564456653 ∧ GridScore 10000000 138350580552821637120 17937464 :=
  checked_bundle (m:=61) (d:=38) (J:=3) (z:=5) s3_b17_l8_k272_385.1 s3_b17_l8_k272_398.2 (by decide)
private theorem s3_b17_l8_k272_400 : OddCensus 147573952589676412928 2170009391262841118 ∧ GridScore 10000000 147573952589676412928 17947268 :=
  checked_bundle (m:=61) (d:=38) (J:=3) (z:=5) s3_b17_l8_k272_386.1 s3_b17_l8_k272_399.2 (by decide)
private theorem s3_b17_l8_k272_401 : OddCensus 166020696663385964544 2333310418077114928 ∧ GridScore 10000000 166020696663385964544 17964836 :=
  checked_bundle (m:=62) (d:=39) (J:=3) (z:=5) s3_b17_l8_k272_392.1 s3_b17_l8_k272_400.2 (by decide)
private theorem s3_b17_l8_k272_402 : OddCensus 184467440737095516160 2587806136780154278 ∧ GridScore 10000000 184467440737095516160 17980424 :=
  checked_bundle (m:=62) (d:=39) (J:=3) (z:=5) s3_b17_l8_k272_393.1 s3_b17_l8_k272_401.2 (by decide)
private theorem s3_b17_l8_k272_403 : OddCensus 202914184810805067776 2751217003699996093 ∧ GridScore 10000000 202914184810805067776 17993983 :=
  checked_bundle (m:=64) (d:=40) (J:=3) (z:=5) s3_b17_l8_k272_391.1 s3_b17_l8_k272_402.2 (by decide)
private theorem s3_b17_l8_k272_404 : OddCensus 221360928884514619392 2862920070829427804 ∧ GridScore 10000000 221360928884514619392 18005741 :=
  checked_bundle (m:=64) (d:=40) (J:=3) (z:=5) s3_b17_l8_k272_392.1 s3_b17_l8_k272_403.2 (by decide)
private theorem s3_b17_l8_k272_405 : OddCensus 239807672958224171008 3327470265383688544 ∧ GridScore 10000000 239807672958224171008 18017304 :=
  checked_bundle (m:=62) (d:=39) (J:=3) (z:=5) s3_b17_l8_k272_396.1 s3_b17_l8_k272_404.2 (by decide)
private theorem s3_b17_l8_k272_406 : OddCensus 258254417031933722624 3666435328621338176 ∧ GridScore 10000000 258254417031933722624 18028225 :=
  checked_bundle (m:=61) (d:=38) (J:=3) (z:=5) s3_b17_l8_k272_393.1 s3_b17_l8_k272_405.2 (by decide)
private theorem s3_b17_l8_k272_407 : OddCensus 276701161105643274240 3797262212937565657 ∧ GridScore 10000000 276701161105643274240 18038028 :=
  checked_bundle (m:=61) (d:=38) (J:=3) (z:=5) s3_b17_l8_k272_393.1 s3_b17_l8_k272_406.2 (by decide)
private theorem s3_b17_l8_k272_408 : OddCensus 295147905179352825856 4097718935557908073 ∧ GridScore 10000000 295147905179352825856 18047284 :=
  checked_bundle (m:=64) (d:=40) (J:=3) (z:=5) s3_b17_l8_k272_395.1 s3_b17_l8_k272_407.2 (by decide)
private theorem s3_b17_l8_k272_409 : OddCensus 332041393326771929088 4495046818436146828 ∧ GridScore 10000000 332041393326771929088 18064207 :=
  checked_bundle (m:=63) (d:=39) (J:=3) (z:=5) s3_b17_l8_k272_392.1 s3_b17_l8_k272_408.2 (by decide)
private theorem s3_b17_l8_k272_410 : OddCensus 368934881474191032320 5050691214564081364 ∧ GridScore 10000000 368934881474191032320 18079419 :=
  checked_bundle (m:=61) (d:=38) (J:=3) (z:=5) s3_b17_l8_k272_396.1 s3_b17_l8_k272_409.2 (by decide)
private theorem s3_b17_l8_k272_411 : OddCensus 405828369621610135552 5415118402175633685 ∧ GridScore 10000000 405828369621610135552 18092763 :=
  checked_bundle (m:=65) (d:=41) (J:=3) (z:=5) s3_b17_l8_k272_403.1 s3_b17_l8_k272_410.2 (by decide)
private theorem s3_b17_l8_k272_412 : OddCensus 442721857769029238784 5526821469305065396 ∧ GridScore 10000000 442721857769029238784 18104112 :=
  checked_bundle (m:=65) (d:=41) (J:=3) (z:=5) s3_b17_l8_k272_404.1 s3_b17_l8_k272_411.2 (by decide)
private theorem s3_b17_l8_k272_413 : OddCensus 479615345916448342016 6475843495314077798 ∧ GridScore 10000000 479615345916448342016 18115364 :=
  checked_bundle (m:=62) (d:=39) (J:=3) (z:=5) s3_b17_l8_k272_404.1 s3_b17_l8_k272_412.2 (by decide)
private theorem s3_b17_l8_k272_414 : OddCensus 516508834063867445248 6927005147590518413 ∧ GridScore 10000000 516508834063867445248 18125681 :=
  checked_bundle (m:=64) (d:=40) (J:=3) (z:=5) s3_b17_l8_k272_402.1 s3_b17_l8_k272_413.2 (by decide)
private theorem s3_b17_l8_k272_415 : OddCensus 553402322211286548480 7539383024617502892 ∧ GridScore 10000000 553402322211286548480 18135413 :=
  checked_bundle (m:=63) (d:=39) (J:=3) (z:=5) s3_b17_l8_k272_398.1 s3_b17_l8_k272_414.2 (by decide)
private theorem s3_b17_l8_k272_416 : OddCensus 590295810358705651712 7934712982895130131 ∧ GridScore 10000000 590295810358705651712 18144375 :=
  checked_bundle (m:=64) (d:=40) (J:=3) (z:=5) s3_b17_l8_k272_403.1 s3_b17_l8_k272_415.2 (by decide)
private theorem s3_b17_l8_k272_417 : OddCensus 664082786653543858176 8069958883801864766 ∧ GridScore 10000000 664082786653543858176 18159566 :=
  checked_bundle (m:=64) (d:=40) (J:=3) (z:=5) s3_b17_l8_k272_404.1 s3_b17_l8_k272_416.2 (by decide)
private theorem s3_b17_l8_k272_418 : OddCensus 737869762948382064640 9741313943755847965 ∧ GridScore 10000000 737869762948382064640 18174235 :=
  checked_bundle (m:=64) (d:=40) (J:=3) (z:=5) s3_b17_l8_k272_406.1 s3_b17_l8_k272_417.2 (by decide)
private theorem s3_b17_l8_k272_419 : OddCensus 811656739243220271104 10211891525696945513 ∧ GridScore 10000000 811656739243220271104 18186817 :=
  checked_bundle (m:=66) (d:=41) (J:=3) (z:=5) s3_b17_l8_k272_403.1 s3_b17_l8_k272_418.2 (by decide)
private theorem s3_b17_l8_k272_420 : OddCensus 885443715538058477568 10323594592826377224 ∧ GridScore 10000000 885443715538058477568 18197417 :=
  checked_bundle (m:=66) (d:=41) (J:=3) (z:=5) s3_b17_l8_k272_404.1 s3_b17_l8_k272_419.2 (by decide)
private theorem s3_b17_l8_k272_421 : OddCensus 959230691832896684032 12305605037894802271 ∧ GridScore 10000000 959230691832896684032 18208108 :=
  checked_bundle (m:=64) (d:=40) (J:=3) (z:=5) s3_b17_l8_k272_409.1 s3_b17_l8_k272_420.2 (by decide)
private theorem s3_b17_l8_k272_422 : OddCensus 1033017668127734890496 13586758643779612393 ∧ GridScore 10000000 1033017668127734890496 18218226 :=
  checked_bundle (m:=65) (d:=41) (J:=3) (z:=5) s3_b17_l8_k272_414.1 s3_b17_l8_k272_421.2 (by decide)
private theorem s3_b17_l8_k272_423 : OddCensus 1106804644422573096960 13729089236184809634 ∧ GridScore 10000000 1106804644422573096960 18227087 :=
  checked_bundle (m:=64) (d:=40) (J:=3) (z:=5) s3_b17_l8_k272_410.1 s3_b17_l8_k272_422.2 (by decide)
private theorem s3_b17_l8_k272_424 : OddCensus 1180591620717411303424 14961356225958434782 ∧ GridScore 10000000 1180591620717411303424 18235536 :=
  checked_bundle (m:=64) (d:=40) (J:=3) (z:=5) s3_b17_l8_k272_411.1 s3_b17_l8_k272_423.2 (by decide)
private theorem s3_b17_l8_k272_425 : OddCensus 1328165573307087716352 15940899095249939320 ∧ GridScore 10000000 1328165573307087716352 18250539 :=
  checked_bundle (m:=64) (d:=40) (J:=3) (z:=5) s3_b17_l8_k272_412.1 s3_b17_l8_k272_424.2 (by decide)
private theorem s3_b17_l8_k272_426 : OddCensus 1475739525896764129280 18919302017717511428 ∧ GridScore 10000000 1475739525896764129280 18264784 :=
  checked_bundle (m:=62) (d:=39) (J:=3) (z:=5) s3_b17_l8_k272_417.1 s3_b17_l8_k272_425.2 (by decide)
private theorem s3_b17_l8_k272_427 : OddCensus 1623313478486440542208 19589911973452260590 ∧ GridScore 10000000 1623313478486440542208 18276852 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_417.1 s3_b17_l8_k272_426.2 (by decide)
private theorem s3_b17_l8_k272_428 : OddCensus 1770887431076116955136 19589911973452260590 ∧ GridScore 10000000 1770887431076116955136 18286909 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_417.1 s3_b17_l8_k272_427.2 (by decide)
private theorem s3_b17_l8_k272_429 : OddCensus 1918461383665793368064 23667532488941872728 ∧ GridScore 10000000 1918461383665793368064 18297190 :=
  checked_bundle (m:=64) (d:=40) (J:=3) (z:=5) s3_b17_l8_k272_417.1 s3_b17_l8_k272_428.2 (by decide)
private theorem s3_b17_l8_k272_430 : OddCensus 2066035336255469780992 25578691452582891963 ∧ GridScore 10000000 2066035336255469780992 18306714 :=
  checked_bundle (m:=66) (d:=41) (J:=3) (z:=5) s3_b17_l8_k272_414.1 s3_b17_l8_k272_429.2 (by decide)
private theorem s3_b17_l8_k272_431 : OddCensus 2213609288845146193920 27048596228562997594 ∧ GridScore 10000000 2213609288845146193920 18315443 :=
  checked_bundle (m:=65) (d:=41) (J:=3) (z:=5) s3_b17_l8_k272_423.1 s3_b17_l8_k272_430.2 (by decide)
private theorem s3_b17_l8_k272_432 : OddCensus 2361183241434822606848 27603524227301970960 ∧ GridScore 10000000 2361183241434822606848 18323237 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_420.1 s3_b17_l8_k272_431.2 (by decide)
private theorem s3_b17_l8_k272_433 : OddCensus 2656331146614175432704 30451982449792713026 ∧ GridScore 10000000 2656331146614175432704 18337567 :=
  checked_bundle (m:=66) (d:=41) (J:=3) (z:=5) s3_b17_l8_k272_417.1 s3_b17_l8_k272_432.2 (by decide)
private theorem s3_b17_l8_k272_434 : OddCensus 2951479051793528258560 35853674770745170935 ∧ GridScore 10000000 2951479051793528258560 18351065 :=
  checked_bundle (m:=66) (d:=41) (J:=3) (z:=5) s3_b17_l8_k272_418.1 s3_b17_l8_k272_433.2 (by decide)
private theorem s3_b17_l8_k272_435 : OddCensus 3246626956972881084416 38980805274550730968 ∧ GridScore 10000000 3246626956972881084416 18363072 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_425.1 s3_b17_l8_k272_434.2 (by decide)
private theorem s3_b17_l8_k272_436 : OddCensus 3541774862152233910272 38980805274550730968 ∧ GridScore 10000000 3541774862152233910272 18373078 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_425.1 s3_b17_l8_k272_435.2 (by decide)
private theorem s3_b17_l8_k272_437 : OddCensus 3836922767331586736128 45878640386881074661 ∧ GridScore 10000000 3836922767331586736128 18383043 :=
  checked_bundle (m:=66) (d:=41) (J:=3) (z:=5) s3_b17_l8_k272_421.1 s3_b17_l8_k272_436.2 (by decide)
private theorem s3_b17_l8_k272_438 : OddCensus 4132070672510939561984 48389794697578250150 ∧ GridScore 10000000 4132070672510939561984 18392052 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_427.1 s3_b17_l8_k272_437.2 (by decide)
private theorem s3_b17_l8_k272_439 : OddCensus 4427218577690292387840 51032461846169556734 ∧ GridScore 10000000 4427218577690292387840 18400286 :=
  checked_bundle (m:=66) (d:=41) (J:=3) (z:=5) s3_b17_l8_k272_423.1 s3_b17_l8_k272_438.2 (by decide)
private theorem s3_b17_l8_k272_440 : OddCensus 4722366482869645213696 53994238705401898382 ∧ GridScore 10000000 4722366482869645213696 18407909 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_428.1 s3_b17_l8_k272_439.2 (by decide)
private theorem s3_b17_l8_k272_441 : OddCensus 5312662293228350865408 60138550721534079435 ∧ GridScore 10000000 5312662293228350865408 18422059 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_430.1 s3_b17_l8_k272_440.2 (by decide)
private theorem s3_b17_l8_k272_442 : OddCensus 5902958103587056517120 67368432042339382978 ∧ GridScore 10000000 5902958103587056517120 18434740 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_431.1 s3_b17_l8_k272_441.2 (by decide)
private theorem s3_b17_l8_k272_443 : OddCensus 6493253913945762168832 73270599675155941262 ∧ GridScore 10000000 6493253913945762168832 18446025 :=
  checked_bundle (m:=69) (d:=43) (J:=3) (z:=5) s3_b17_l8_k272_429.1 s3_b17_l8_k272_442.2 (by decide)
private theorem s3_b17_l8_k272_444 : OddCensus 7083549724304467820544 75181758638796960497 ∧ GridScore 10000000 7083549724304467820544 18455674 :=
  checked_bundle (m:=69) (d:=43) (J:=3) (z:=5) s3_b17_l8_k272_430.1 s3_b17_l8_k272_443.2 (by decide)
private theorem s3_b17_l8_k272_445 : OddCensus 7673845534663173472256 87693463674171952143 ∧ GridScore 10000000 7673845534663173472256 18465197 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_434.1 s3_b17_l8_k272_444.2 (by decide)
private theorem s3_b17_l8_k272_446 : OddCensus 8264141345021879123968 96425038185801160408 ∧ GridScore 10000000 8264141345021879123968 18474173 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_435.1 s3_b17_l8_k272_445.2 (by decide)
private theorem s3_b17_l8_k272_447 : OddCensus 8854437155380584775680 96580570722802710088 ∧ GridScore 10000000 8854437155380584775680 18481965 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_436.1 s3_b17_l8_k272_446.2 (by decide)
private theorem s3_b17_l8_k272_448 : OddCensus 9444732965739290427392 102340547267627908000 ∧ GridScore 10000000 9444732965739290427392 18489189 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_436.1 s3_b17_l8_k272_447.2 (by decide)
private theorem s3_b17_l8_k272_449 : OddCensus 10625324586456701730816 117509513235480625094 ∧ GridScore 10000000 10625324586456701730816 18503014 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_438.1 s3_b17_l8_k272_448.2 (by decide)
private theorem s3_b17_l8_k272_450 : OddCensus 11805916207174113034240 131516600936720777822 ∧ GridScore 10000000 11805916207174113034240 18515392 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_439.1 s3_b17_l8_k272_449.2 (by decide)
private theorem s3_b17_l8_k272_451 : OddCensus 12986507827891524337664 143867714305642943190 ∧ GridScore 10000000 12986507827891524337664 18526471 :=
  checked_bundle (m:=70) (d:=44) (J:=3) (z:=5) s3_b17_l8_k272_442.1 s3_b17_l8_k272_450.2 (by decide)
private theorem s3_b17_l8_k272_452 : OddCensus 14167099448608935641088 147595929070006387218 ∧ GridScore 10000000 14167099448608935641088 18535943 :=
  checked_bundle (m:=69) (d:=43) (J:=3) (z:=5) s3_b17_l8_k272_438.1 s3_b17_l8_k272_451.2 (by decide)
private theorem s3_b17_l8_k272_453 : OddCensus 15347691069326346944512 170892477312191395714 ∧ GridScore 10000000 15347691069326346944512 18545222 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_442.1 s3_b17_l8_k272_452.2 (by decide)
private theorem s3_b17_l8_k272_454 : OddCensus 16528282690043758247936 178001906670937069717 ∧ GridScore 10000000 16528282690043758247936 18553507 :=
  checked_bundle (m:=69) (d:=43) (J:=3) (z:=5) s3_b17_l8_k272_440.1 s3_b17_l8_k272_453.2 (by decide)
private theorem s3_b17_l8_k272_455 : OddCensus 17708874310761169551360 190381289535300918737 ∧ GridScore 10000000 17708874310761169551360 18561187 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_444.1 s3_b17_l8_k272_454.2 (by decide)
private theorem s3_b17_l8_k272_456 : OddCensus 18889465931478580854784 201745710087949764881 ∧ GridScore 10000000 18889465931478580854784 18568308 :=
  checked_bundle (m:=67) (d:=42) (J:=3) (z:=5) s3_b17_l8_k272_444.1 s3_b17_l8_k272_455.2 (by decide)
private theorem s3_b17_l8_k272_457 : OddCensus 21250649172913403461632 222079801233798146864 ∧ GridScore 10000000 21250649172913403461632 18581372 :=
  checked_bundle (m:=69) (d:=43) (J:=3) (z:=5) s3_b17_l8_k272_443.1 s3_b17_l8_k272_456.2 (by decide)
private theorem s3_b17_l8_k272_458 : OddCensus 23611832414348226068480 248792493790546200366 ∧ GridScore 10000000 23611832414348226068480 18593080 :=
  checked_bundle (m:=69) (d:=43) (J:=3) (z:=5) s3_b17_l8_k272_444.1 s3_b17_l8_k272_457.2 (by decide)
private theorem s3_b17_l8_k272_459 : OddCensus 25973015655783048675328 280109047480482323122 ∧ GridScore 10000000 25973015655783048675328 18603865 :=
  checked_bundle (m:=71) (d:=44) (J:=3) (z:=5) s3_b17_l8_k272_442.1 s3_b17_l8_k272_458.2 (by decide)
private theorem s3_b17_l8_k272_460 : OddCensus 28334198897217871282176 286011215113298881406 ∧ GridScore 10000000 28334198897217871282176 18613042 :=
  checked_bundle (m:=71) (d:=44) (J:=3) (z:=5) s3_b17_l8_k272_443.1 s3_b17_l8_k272_459.2 (by decide)
private theorem s3_b17_l8_k272_461 : OddCensus 30695382138652693889024 319794373060766018491 ∧ GridScore 10000000 30695382138652693889024 18621724 :=
  checked_bundle (m:=69) (d:=43) (J:=3) (z:=5) s3_b17_l8_k272_447.1 s3_b17_l8_k272_460.2 (by decide)
private theorem s3_b17_l8_k272_462 : OddCensus 33056565380087516495872 338844134728265287748 ∧ GridScore 10000000 33056565380087516495872 18629609 :=
  checked_bundle (m:=70) (d:=44) (J:=3) (z:=5) s3_b17_l8_k272_452.1 s3_b17_l8_k272_461.2 (by decide)
private theorem s3_b17_l8_k272_463 : OddCensus 35417748621522339102720 365524849166550967764 ∧ GridScore 10000000 35417748621522339102720 18636981 :=
  checked_bundle (m:=69) (d:=43) (J:=3) (z:=5) s3_b17_l8_k272_449.1 s3_b17_l8_k272_462.2 (by decide)
private theorem s3_b17_l8_k272_464 : OddCensus 37778931862957161709568 390326382759658002031 ∧ GridScore 10000000 37778931862957161709568 18643869 :=
  checked_bundle (m:=69) (d:=43) (J:=3) (z:=5) s3_b17_l8_k272_449.1 s3_b17_l8_k272_463.2 (by decide)
private theorem s3_b17_l8_k272_465 : OddCensus 42501298345826806923264 431243556877860445517 ∧ GridScore 10000000 42501298345826806923264 18656553 :=
  checked_bundle (m:=70) (d:=44) (J:=3) (z:=5) s3_b17_l8_k272_456.1 s3_b17_l8_k272_464.2 (by decide)
private theorem s3_b17_l8_k272_466 : OddCensus 47223664828696452136960 489827289155360607606 ∧ GridScore 10000000 47223664828696452136960 18668078 :=
  checked_bundle (m:=70) (d:=44) (J:=3) (z:=5) s3_b17_l8_k272_457.1 s3_b17_l8_k272_465.2 (by decide)
private theorem s3_b17_l8_k272_467 : OddCensus 51946031311566097350656 507923343234746894679 ∧ GridScore 10000000 51946031311566097350656 18677856 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_454.1 s3_b17_l8_k272_466.2 (by decide)
private theorem s3_b17_l8_k272_468 : OddCensus 56668397794435742564352 531667146651759589843 ∧ GridScore 10000000 56668397794435742564352 18686386 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_456.1 s3_b17_l8_k272_467.2 (by decide)
private theorem s3_b17_l8_k272_469 : OddCensus 61390764277305387778048 624355817665348344076 ∧ GridScore 10000000 61390764277305387778048 18694862 :=
  checked_bundle (m:=70) (d:=44) (J:=3) (z:=5) s3_b17_l8_k272_459.1 s3_b17_l8_k272_468.2 (by decide)
private theorem s3_b17_l8_k272_470 : OddCensus 66113130760175032991744 667479191914977197125 ∧ GridScore 10000000 66113130760175032991744 18702629 :=
  checked_bundle (m:=70) (d:=44) (J:=3) (z:=5) s3_b17_l8_k272_460.1 s3_b17_l8_k272_469.2 (by decide)
private theorem s3_b17_l8_k272_471 : OddCensus 70835497243044678205440 702290784377283819551 ∧ GridScore 10000000 70835497243044678205440 18709711 :=
  checked_bundle (m:=70) (d:=44) (J:=3) (z:=5) s3_b17_l8_k272_461.1 s3_b17_l8_k272_470.2 (by decide)
private theorem s3_b17_l8_k272_472 : OddCensus 75557863725914323419136 759590187176434868914 ∧ GridScore 10000000 75557863725914323419136 18716414 :=
  checked_bundle (m:=70) (d:=44) (J:=3) (z:=5) s3_b17_l8_k272_462.1 s3_b17_l8_k272_471.2 (by decide)
private theorem s3_b17_l8_k272_473 : OddCensus 85002596691653613846528 839967556402378585313 ∧ GridScore 10000000 85002596691653613846528 18728767 :=
  checked_bundle (m:=71) (d:=44) (J:=3) (z:=5) s3_b17_l8_k272_456.1 s3_b17_l8_k272_472.2 (by decide)
private theorem s3_b17_l8_k272_474 : OddCensus 94447329657392904273920 955652622127188806615 ∧ GridScore 10000000 94447329657392904273920 18740010 :=
  checked_bundle (m:=69) (d:=43) (J:=3) (z:=5) s3_b17_l8_k272_460.1 s3_b17_l8_k272_473.2 (by decide)
private theorem s3_b17_l8_k272_475 : OddCensus 103892062623132194701312 998687007855884937672 ∧ GridScore 10000000 103892062623132194701312 18749623 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_462.1 s3_b17_l8_k272_474.2 (by decide)
private theorem s3_b17_l8_k272_476 : OddCensus 113336795588871485128704 1039916989168401271157 ∧ GridScore 10000000 113336795588871485128704 18757965 :=
  checked_bundle (m:=73) (d:=46) (J:=3) (z:=5) s3_b17_l8_k272_468.1 s3_b17_l8_k272_475.2 (by decide)
private theorem s3_b17_l8_k272_477 : OddCensus 122781528554610775556096 1195388449089639451246 ∧ GridScore 10000000 122781528554610775556096 18766079 :=
  checked_bundle (m:=70) (d:=44) (J:=3) (z:=5) s3_b17_l8_k272_467.1 s3_b17_l8_k272_476.2 (by decide)
private theorem s3_b17_l8_k272_478 : OddCensus 132226261520350065983488 1256047148287385007922 ∧ GridScore 10000000 132226261520350065983488 18773387 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_465.1 s3_b17_l8_k272_477.2 (by decide)
private theorem s3_b17_l8_k272_479 : OddCensus 141670994486089356410880 1383497450251480719211 ∧ GridScore 10000000 141670994486089356410880 18780363 :=
  checked_bundle (m:=71) (d:=44) (J:=3) (z:=5) s3_b17_l8_k272_461.1 s3_b17_l8_k272_478.2 (by decide)
private theorem s3_b17_l8_k272_480 : OddCensus 151115727451828646838272 1493131260617490346471 ∧ GridScore 10000000 151115727451828646838272 18786951 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_467.1 s3_b17_l8_k272_479.2 (by decide)
private theorem s3_b17_l8_k272_481 : OddCensus 170005193383307227693056 1521431456343189064729 ∧ GridScore 10000000 170005193383307227693056 18798138 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_468.1 s3_b17_l8_k272_480.2 (by decide)
private theorem s3_b17_l8_k272_482 : OddCensus 188894659314785808547840 1779080845638682731443 ∧ GridScore 10000000 188894659314785808547840 18808603 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_469.1 s3_b17_l8_k272_481.2 (by decide)
private theorem s3_b17_l8_k272_483 : OddCensus 207784125246264389402624 1925263866980342429437 ∧ GridScore 10000000 207784125246264389402624 18817869 :=
  checked_bundle (m:=74) (d:=46) (J:=3) (z:=5) s3_b17_l8_k272_467.1 s3_b17_l8_k272_482.2 (by decide)
private theorem s3_b17_l8_k272_484 : OddCensus 226673591177742970257408 1949007670397355124601 ∧ GridScore 10000000 226673591177742970257408 18825686 :=
  checked_bundle (m:=74) (d:=46) (J:=3) (z:=5) s3_b17_l8_k272_468.1 s3_b17_l8_k272_483.2 (by decide)
private theorem s3_b17_l8_k272_485 : OddCensus 245563057109221551112192 2324614020939522797642 ∧ GridScore 10000000 245563057109221551112192 18833575 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_473.1 s3_b17_l8_k272_484.2 (by decide)
private theorem s3_b17_l8_k272_486 : OddCensus 264452523040700131966976 2485018346912741687029 ∧ GridScore 10000000 264452523040700131966976 18840804 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_473.1 s3_b17_l8_k272_485.2 (by decide)
private theorem s3_b17_l8_k272_487 : OddCensus 283341988972178712821760 2605259804946237931425 ∧ GridScore 10000000 283341988972178712821760 18847372 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_474.1 s3_b17_l8_k272_486.2 (by decide)
private theorem s3_b17_l8_k272_488 : OddCensus 302231454903657293676544 2813254908956838974963 ∧ GridScore 10000000 302231454903657293676544 18853578 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_475.1 s3_b17_l8_k272_487.2 (by decide)
private theorem s3_b17_l8_k272_489 : OddCensus 340010386766614455386112 3019445608551260220929 ∧ GridScore 10000000 340010386766614455386112 18864679 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_476.1 s3_b17_l8_k272_488.2 (by decide)
private theorem s3_b17_l8_k272_490 : OddCensus 377789318629571617095680 3500282112727622202886 ∧ GridScore 10000000 377789318629571617095680 18874974 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_477.1 s3_b17_l8_k272_489.2 (by decide)
private theorem s3_b17_l8_k272_491 : OddCensus 415568250492528778805248 3688348059865952997001 ∧ GridScore 10000000 415568250492528778805248 18883850 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_480.1 s3_b17_l8_k272_490.2 (by decide)
private theorem s3_b17_l8_k272_492 : OddCensus 453347182355485940514816 3716648255591651715259 ∧ GridScore 10000000 453347182355485940514816 18891303 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_481.1 s3_b17_l8_k272_491.2 (by decide)
private theorem s3_b17_l8_k272_493 : OddCensus 491126114218443102224384 4486167993108791466293 ∧ GridScore 10000000 491126114218443102224384 18898916 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_481.1 s3_b17_l8_k272_492.2 (by decide)
private theorem s3_b17_l8_k272_494 : OddCensus 528905046081400263933952 4655685103699382401868 ∧ GridScore 10000000 528905046081400263933952 18905688 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_481.1 s3_b17_l8_k272_493.2 (by decide)
private theorem s3_b17_l8_k272_495 : OddCensus 566683977944357425643520 5078295211276780981063 ∧ GridScore 10000000 566683977944357425643520 18912090 :=
  checked_bundle (m:=72) (d:=45) (J:=3) (z:=5) s3_b17_l8_k272_482.1 s3_b17_l8_k272_494.2 (by decide)
private theorem s3_b17_l8_k272_496 : OddCensus 604462909807314587353088 5241832869270049100396 ∧ GridScore 10000000 604462909807314587353088 18917872 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_484.1 s3_b17_l8_k272_495.2 (by decide)
private theorem s3_b17_l8_k272_497 : OddCensus 680020773533228910772224 5773453027579975669003 ∧ GridScore 10000000 680020773533228910772224 18928485 :=
  checked_bundle (m:=74) (d:=46) (J:=3) (z:=5) s3_b17_l8_k272_481.1 s3_b17_l8_k272_496.2 (by decide)
private theorem s3_b17_l8_k272_498 : OddCensus 755578637259143234191360 6739772678748267103096 ∧ GridScore 10000000 755578637259143234191360 18938397 :=
  checked_bundle (m:=74) (d:=46) (J:=3) (z:=5) s3_b17_l8_k272_482.1 s3_b17_l8_k272_497.2 (by decide)
private theorem s3_b17_l8_k272_499 : OddCensus 831136500985057557610496 7094953871820480352689 ∧ GridScore 10000000 831136500985057557610496 18946934 :=
  checked_bundle (m:=76) (d:=48) (J:=3) (z:=5) s3_b17_l8_k272_492.1 s3_b17_l8_k272_498.2 (by decide)
private theorem s3_b17_l8_k272_500 : OddCensus 906694364710971881029632 7409879207048185521989 ∧ GridScore 10000000 906694364710971881029632 18954364 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_489.1 s3_b17_l8_k272_499.2 (by decide)
private theorem s3_b17_l8_k272_501 : OddCensus 982252228436886204448768 8702646377794702704053 ∧ GridScore 10000000 982252228436886204448768 18961748 :=
  checked_bundle (m:=74) (d:=46) (J:=3) (z:=5) s3_b17_l8_k272_485.1 s3_b17_l8_k272_500.2 (by decide)
private theorem s3_b17_l8_k272_502 : OddCensus 1057810092162800527867904 8988324110848778829211 ∧ GridScore 10000000 1057810092162800527867904 18968285 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_490.1 s3_b17_l8_k272_501.2 (by decide)
private theorem s3_b17_l8_k272_503 : OddCensus 1133367955888714851287040 9691962423674215605215 ∧ GridScore 10000000 1133367955888714851287040 18974394 :=
  checked_bundle (m:=74) (d:=46) (J:=3) (z:=5) s3_b17_l8_k272_487.1 s3_b17_l8_k272_502.2 (by decide)
private theorem s3_b17_l8_k272_504 : OddCensus 1208925819614629174706176 10272124778351569106053 ∧ GridScore 10000000 1208925819614629174706176 18980059 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_492.1 s3_b17_l8_k272_503.2 (by decide)
private theorem s3_b17_l8_k272_505 : OddCensus 1360041547066457821544448 11071818390854179417883 ∧ GridScore 10000000 1360041547066457821544448 18990235 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_493.1 s3_b17_l8_k272_504.2 (by decide)
private theorem s3_b17_l8_k272_506 : OddCensus 1511157274518286468382720 12761554008646400257918 ∧ GridScore 10000000 1511157274518286468382720 18999619 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_495.1 s3_b17_l8_k272_505.2 (by decide)
private theorem s3_b17_l8_k272_507 : OddCensus 1662273001970115115220992 13161933966740392774117 ∧ GridScore 10000000 1662273001970115115220992 19007538 :=
  checked_bundle (m:=77) (d:=48) (J:=3) (z:=5) s3_b17_l8_k272_492.1 s3_b17_l8_k272_506.2 (by decide)
private theorem s3_b17_l8_k272_508 : OddCensus 1813388729421943762059264 13931453704257532525151 ∧ GridScore 10000000 1813388729421943762059264 19014523 :=
  checked_bundle (m:=77) (d:=48) (J:=3) (z:=5) s3_b17_l8_k272_493.1 s3_b17_l8_k272_507.2 (by decide)
private theorem s3_b17_l8_k272_509 : OddCensus 1964504456873772408897536 16618248275366349030481 ∧ GridScore 10000000 1964504456873772408897536 19021573 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_498.1 s3_b17_l8_k272_508.2 (by decide)
private theorem s3_b17_l8_k272_510 : OddCensus 2115620184325601055735808 17685682800005109794950 ∧ GridScore 10000000 2115620184325601055735808 19028004 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_498.1 s3_b17_l8_k272_509.2 (by decide)
private theorem s3_b17_l8_k272_511 : OddCensus 2266735911777429702574080 18071037868062793605339 ∧ GridScore 10000000 2266735911777429702574080 19033699 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_499.1 s3_b17_l8_k272_510.2 (by decide)
private theorem s3_b17_l8_k272_512 : OddCensus 2417851639229258349412352 19483571602914730099904 ∧ GridScore 10000000 2417851639229258349412352 19039072 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_500.1 s3_b17_l8_k272_511.2 (by decide)
private theorem s3_b17_l8_k272_513 : OddCensus 2720083094132915643088896 21873947173285478607233 ∧ GridScore 10000000 2720083094132915643088896 19049125 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_501.1 s3_b17_l8_k272_512.2 (by decide)
private theorem s3_b17_l8_k272_514 : OddCensus 3022314549036572936765440 24883885968042659140309 ∧ GridScore 10000000 3022314549036572936765440 19058274 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_504.1 s3_b17_l8_k272_513.2 (by decide)
private theorem s3_b17_l8_k272_515 : OddCensus 3324546003940230230441984 25683579580545269452139 ∧ GridScore 10000000 3324546003940230230441984 19066000 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_505.1 s3_b17_l8_k272_514.2 (by decide)
private theorem s3_b17_l8_k272_516 : OddCensus 3626777458843887524118528 27373315198337490292174 ∧ GridScore 10000000 3626777458843887524118528 19072862 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_506.1 s3_b17_l8_k272_515.2 (by decide)
private theorem s3_b17_l8_k272_517 : OddCensus 3929008913747544817795072 32468500843270695799468 ∧ GridScore 10000000 3929008913747544817795072 19079749 :=
  checked_bundle (m:=77) (d:=48) (J:=3) (z:=5) s3_b17_l8_k272_502.1 s3_b17_l8_k272_516.2 (by decide)
private theorem s3_b17_l8_k272_518 : OddCensus 4231240368651202111471616 33305176701546068252360 ∧ GridScore 10000000 4231240368651202111471616 19085804 :=
  checked_bundle (m:=77) (d:=48) (J:=3) (z:=5) s3_b17_l8_k272_503.1 s3_b17_l8_k272_517.2 (by decide)
private theorem s3_b17_l8_k272_519 : OddCensus 4533471823554859405148160 35114101959225019279417 ∧ GridScore 10000000 4533471823554859405148160 19091337 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_507.1 s3_b17_l8_k272_518.2 (by decide)
private theorem s3_b17_l8_k272_520 : OddCensus 4835703278458516698824704 38048664621005151120185 ∧ GridScore 10000000 4835703278458516698824704 19096583 :=
  checked_bundle (m:=75) (d:=47) (J:=3) (z:=5) s3_b17_l8_k272_508.1 s3_b17_l8_k272_519.2 (by decide)
private theorem s3_b17_l8_k272_521 : OddCensus 5440166188265831286177792 41097411142092623434492 ∧ GridScore 10000000 5440166188265831286177792 19106027 :=
  checked_bundle (m:=77) (d:=48) (J:=3) (z:=5) s3_b17_l8_k272_506.1 s3_b17_l8_k272_520.2 (by decide)
private theorem s3_b17_l8_k272_522 : OddCensus 6044629098073145873530880 46220433955760986480120 ∧ GridScore 10000000 6044629098073145873530880 19114524 :=
  checked_bundle (m:=77) (d:=48) (J:=3) (z:=5) s3_b17_l8_k272_507.1 s3_b17_l8_k272_521.2 (by decide)
private theorem s3_b17_l8_k272_523 : OddCensus 6649092007880460460883968 51097469552667658675745 ∧ GridScore 10000000 6649092007880460460883968 19122209 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_513.1 s3_b17_l8_k272_522.2 (by decide)
private theorem s3_b17_l8_k272_524 : OddCensus 7253554917687775048237056 53258037527216485737104 ∧ GridScore 10000000 7253554917687775048237056 19128884 :=
  checked_bundle (m:=79) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_506.1 s3_b17_l8_k272_523.2 (by decide)
private theorem s3_b17_l8_k272_525 : OddCensus 7858017827495089635590144 60189468500174444559811 ∧ GridScore 10000000 7858017827495089635590144 19135268 :=
  checked_bundle (m:=77) (d:=48) (J:=3) (z:=5) s3_b17_l8_k272_510.1 s3_b17_l8_k272_524.2 (by decide)
private theorem s3_b17_l8_k272_526 : OddCensus 8462480737302404222943232 63902718172565215377814 ∧ GridScore 10000000 8462480737302404222943232 19141077 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_516.1 s3_b17_l8_k272_525.2 (by decide)
private theorem s3_b17_l8_k272_527 : OddCensus 9066943647109718810296320 66710000158658435394194 ∧ GridScore 10000000 9066943647109718810296320 19146333 :=
  checked_bundle (m:=77) (d:=48) (J:=3) (z:=5) s3_b17_l8_k272_512.1 s3_b17_l8_k272_526.2 (by decide)
private theorem s3_b17_l8_k272_528 : OddCensus 9671406556917033397649408 73823018584603554430952 ∧ GridScore 10000000 9671406556917033397649408 19151422 :=
  checked_bundle (m:=77) (d:=48) (J:=3) (z:=5) s3_b17_l8_k272_513.1 s3_b17_l8_k272_527.2 (by decide)
private theorem s3_b17_l8_k272_529 : OddCensus 10880332376531662572355584 78949385528298289382185 ∧ GridScore 10000000 10880332376531662572355584 19160493 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_519.1 s3_b17_l8_k272_528.2 (by decide)
private theorem s3_b17_l8_k272_530 : OddCensus 12089258196146291747061760 89189828784923966240081 ∧ GridScore 10000000 12089258196146291747061760 19168691 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_520.1 s3_b17_l8_k272_529.2 (by decide)
private theorem s3_b17_l8_k272_531 : OddCensus 13298184015760920921767936 96266090351569189037976 ∧ GridScore 10000000 13298184015760920921767936 19175931 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_518.1 s3_b17_l8_k272_530.2 (by decide)
private theorem s3_b17_l8_k272_532 : OddCensus 14507109835375550096474112 98075015609248140065033 ∧ GridScore 10000000 14507109835375550096474112 19182077 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_519.1 s3_b17_l8_k272_531.2 (by decide)
private theorem s3_b17_l8_k272_533 : OddCensus 15716035654990179271180288 116850394906277563829897 ∧ GridScore 10000000 15716035654990179271180288 19188273 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_523.1 s3_b17_l8_k272_532.2 (by decide)
private theorem s3_b17_l8_k272_534 : OddCensus 16924961474604808445886464 124844316215138059338568 ∧ GridScore 10000000 16924961474604808445886464 19193948 :=
  checked_bundle (m:=77) (d:=48) (J:=3) (z:=5) s3_b17_l8_k272_519.1 s3_b17_l8_k272_533.2 (by decide)
private theorem s3_b17_l8_k272_535 : OddCensus 18133887294219437620592640 126316843475671935908384 ∧ GridScore 10000000 18133887294219437620592640 19198924 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_524.1 s3_b17_l8_k272_534.2 (by decide)
private theorem s3_b17_l8_k272_536 : OddCensus 19342813113834066795298816 140554155043475439748219 ∧ GridScore 10000000 19342813113834066795298816 19203769 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_525.1 s3_b17_l8_k272_535.2 (by decide)
private theorem s3_b17_l8_k272_537 : OddCensus 21760664753063325144711168 154380567296804975599730 ∧ GridScore 10000000 21760664753063325144711168 19212638 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_527.1 s3_b17_l8_k272_536.2 (by decide)
private theorem s3_b17_l8_k272_538 : OddCensus 24178516392292583494123520 175905383982519485392040 ∧ GridScore 10000000 24178516392292583494123520 19220722 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_528.1 s3_b17_l8_k272_537.2 (by decide)
private theorem s3_b17_l8_k272_539 : OddCensus 26596368031521841843535872 186482362540671146385037 ∧ GridScore 10000000 26596368031521841843535872 19227734 :=
  checked_bundle (m:=81) (d:=51) (J:=3) (z:=5) s3_b17_l8_k272_530.1 s3_b17_l8_k272_538.2 (by decide)
private theorem s3_b17_l8_k272_540 : OddCensus 29014219670751100192948224 192631827458704676965426 ∧ GridScore 10000000 29014219670751100192948224 19233770 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_527.1 s3_b17_l8_k272_539.2 (by decide)
private theorem s3_b17_l8_k272_541 : OddCensus 31432071309980358542360576 227571978128867300067576 ∧ GridScore 10000000 31432071309980358542360576 19239804 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_531.1 s3_b17_l8_k272_540.2 (by decide)
private theorem s3_b17_l8_k272_542 : OddCensus 33849922949209616891772928 236351669653356091346225 ∧ GridScore 10000000 33849922949209616891772928 19245176 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_529.1 s3_b17_l8_k272_541.2 (by decide)
private theorem s3_b17_l8_k272_543 : OddCensus 36267774588438875241185280 244192627506159040407593 ∧ GridScore 10000000 36267774588438875241185280 19249986 :=
  checked_bundle (m:=78) (d:=49) (J:=3) (z:=5) s3_b17_l8_k272_532.1 s3_b17_l8_k272_542.2 (by decide)
private theorem s3_b17_l8_k272_544 : OddCensus 38685626227668133590597632 272255644109292706125818 ∧ GridScore 10000000 38685626227668133590597632 19254678 :=
  checked_bundle (m:=81) (d:=51) (J:=3) (z:=5) s3_b17_l8_k272_535.1 s3_b17_l8_k272_543.2 (by decide)
private theorem s3_b17_l8_k272_545 : OddCensus 43521329506126650289422336 285148831301638551394824 ∧ GridScore 10000000 43521329506126650289422336 19262868 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_531.1 s3_b17_l8_k272_544.2 (by decide)
private theorem s3_b17_l8_k272_546 : OddCensus 48357032784585166988247040 318438213384329062814689 ∧ GridScore 10000000 48357032784585166988247040 19270185 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_532.1 s3_b17_l8_k272_545.2 (by decide)
private theorem s3_b17_l8_k272_547 : OddCensus 53192736063043683687071744 359538951822723372697273 ∧ GridScore 10000000 53192736063043683687071744 19276945 :=
  checked_bundle (m:=82) (d:=51) (J:=3) (z:=5) s3_b17_l8_k272_530.1 s3_b17_l8_k272_546.2 (by decide)
private theorem s3_b17_l8_k272_548 : OddCensus 58028439341502200385896448 366615213389368595495168 ∧ GridScore 10000000 58028439341502200385896448 19282689 :=
  checked_bundle (m:=82) (d:=51) (J:=3) (z:=5) s3_b17_l8_k272_531.1 s3_b17_l8_k272_547.2 (by decide)
private theorem s3_b17_l8_k272_549 : OddCensus 62864142619960717084721152 423878266468579483283491 ∧ GridScore 10000000 62864142619960717084721152 19288308 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_536.1 s3_b17_l8_k272_548.2 (by decide)
private theorem s3_b17_l8_k272_550 : OddCensus 67699845898419233783545856 468302794629615704418844 ∧ GridScore 10000000 67699845898419233783545856 19293630 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_537.1 s3_b17_l8_k272_549.2 (by decide)
private theorem s3_b17_l8_k272_551 : OddCensus 72535549176877750482370560 469185135546920579527810 ∧ GridScore 10000000 72535549176877750482370560 19298251 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_537.1 s3_b17_l8_k272_550.2 (by decide)
private theorem s3_b17_l8_k272_552 : OddCensus 77371252455336267181195264 522190409057646649712928 ∧ GridScore 10000000 77371252455336267181195264 19302751 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_538.1 s3_b17_l8_k272_551.2 (by decide)
private theorem s3_b17_l8_k272_553 : OddCensus 87042659012253300578844672 564247844440809871098733 ∧ GridScore 10000000 87042659012253300578844672 19310855 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_539.1 s3_b17_l8_k272_552.2 (by decide)
private theorem s3_b17_l8_k272_554 : OddCensus 96714065569170333976494080 625672699446753681902170 ∧ GridScore 10000000 96714065569170333976494080 19318044 :=
  checked_bundle (m:=81) (d:=51) (J:=3) (z:=5) s3_b17_l8_k272_545.1 s3_b17_l8_k272_553.2 (by decide)
private theorem s3_b17_l8_k272_555 : OddCensus 106385472126087367374143488 663989786830446756751587 ∧ GridScore 10000000 106385472126087367374143488 19324286 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_543.1 s3_b17_l8_k272_554.2 (by decide)
private theorem s3_b17_l8_k272_556 : OddCensus 116056878683004400771792896 704945990625926267738818 ∧ GridScore 10000000 116056878683004400771792896 19329808 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_545.1 s3_b17_l8_k272_555.2 (by decide)
private theorem s3_b17_l8_k272_557 : OddCensus 125728285239921434169442304 804431615290230906147470 ∧ GridScore 10000000 125728285239921434169442304 19335140 :=
  checked_bundle (m:=81) (d:=51) (J:=3) (z:=5) s3_b17_l8_k272_548.1 s3_b17_l8_k272_556.2 (by decide)
private theorem s3_b17_l8_k272_558 : OddCensus 135399691796838467567091712 883277510976858198858176 ∧ GridScore 10000000 135399691796838467567091712 19340159 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_545.1 s3_b17_l8_k272_557.2 (by decide)
private theorem s3_b17_l8_k272_559 : OddCensus 145071098353755500964741120 914757967801869759250984 ∧ GridScore 10000000 145071098353755500964741120 19344663 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_545.1 s3_b17_l8_k272_558.2 (by decide)
private theorem s3_b17_l8_k272_560 : OddCensus 154742504910672534362390528 989234690809154947213264 ∧ GridScore 10000000 154742504910672534362390528 19348925 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_547.1 s3_b17_l8_k272_559.2 (by decide)
private theorem s3_b17_l8_k272_561 : OddCensus 174085318024506601157689344 1096196200415036770766400 ∧ GridScore 10000000 174085318024506601157689344 19356797 :=
  checked_bundle (m:=82) (d:=51) (J:=3) (z:=5) s3_b17_l8_k272_545.1 s3_b17_l8_k272_560.2 (by decide)
private theorem s3_b17_l8_k272_562 : OddCensus 193428131138340667952988160 1216587547664680726100984 ∧ GridScore 10000000 193428131138340667952988160 19363786 :=
  checked_bundle (m:=80) (d:=50) (J:=3) (z:=5) s3_b17_l8_k272_548.1 s3_b17_l8_k272_561.2 (by decide)
private theorem s3_b17_l8_k272_563 : OddCensus 212770944252174734748286976 1308779454195496012215798 ∧ GridScore 10000000 212770944252174734748286976 19369938 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_551.1 s3_b17_l8_k272_562.2 (by decide)
private theorem s3_b17_l8_k272_564 : OddCensus 232113757366008801543585792 1403842163089385303786721 ∧ GridScore 10000000 232113757366008801543585792 19375437 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_553.1 s3_b17_l8_k272_563.2 (by decide)
private theorem s3_b17_l8_k272_565 : OddCensus 251456570479842868338884608 1579252762280486778174597 ∧ GridScore 10000000 251456570479842868338884608 19380671 :=
  checked_bundle (m:=81) (d:=51) (J:=3) (z:=5) s3_b17_l8_k272_556.1 s3_b17_l8_k272_564.2 (by decide)
private theorem s3_b17_l8_k272_566 : OddCensus 270799383593676935134183424 1675165597757472972762155 ∧ GridScore 10000000 270799383593676935134183424 19385430 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_554.1 s3_b17_l8_k272_565.2 (by decide)
private theorem s3_b17_l8_k272_567 : OddCensus 290142196707511001929482240 1820048409818612736704804 ∧ GridScore 10000000 290142196707511001929482240 19389911 :=
  checked_bundle (m:=82) (d:=51) (J:=3) (z:=5) s3_b17_l8_k272_550.1 s3_b17_l8_k272_566.2 (by decide)
private theorem s3_b17_l8_k272_568 : OddCensus 309485009821345068724781056 1917525827494794640064967 ∧ GridScore 10000000 309485009821345068724781056 19394042 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_555.1 s3_b17_l8_k272_567.2 (by decide)
private theorem s3_b17_l8_k272_569 : OddCensus 348170636049013202315378688 2063823093263094055179452 ∧ GridScore 10000000 348170636049013202315378688 19401452 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_557.1 s3_b17_l8_k272_568.2 (by decide)
private theorem s3_b17_l8_k272_570 : OddCensus 386856262276681335905976320 2352567568611865206062155 ∧ GridScore 10000000 386856262276681335905976320 19408209 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_558.1 s3_b17_l8_k272_569.2 (by decide)
private theorem s3_b17_l8_k272_571 : OddCensus 425541888504349469496573952 2510067308790651251862498 ∧ GridScore 10000000 425541888504349469496573952 19414108 :=
  checked_bundle (m:=85) (d:=53) (J:=3) (z:=5) s3_b17_l8_k272_556.1 s3_b17_l8_k272_570.2 (by decide)
private theorem s3_b17_l8_k272_572 : OddCensus 464227514732017603087171584 2609552933454955890271150 ∧ GridScore 10000000 464227514732017603087171584 19419219 :=
  checked_bundle (m:=85) (d:=53) (J:=3) (z:=5) s3_b17_l8_k272_557.1 s3_b17_l8_k272_571.2 (by decide)
private theorem s3_b17_l8_k272_573 : OddCensus 502913140959685736677769216 2985283417374331494314373 ∧ GridScore 10000000 502913140959685736677769216 19424166 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_561.1 s3_b17_l8_k272_572.2 (by decide)
private theorem s3_b17_l8_k272_574 : OddCensus 541598767187353870268366848 3309717906977604042102352 ∧ GridScore 10000000 541598767187353870268366848 19428867 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_562.1 s3_b17_l8_k272_573.2 (by decide)
private theorem s3_b17_l8_k272_575 : OddCensus 580284393415022003858964480 3407765250816934593935768 ∧ GridScore 10000000 580284393415022003858964480 19433062 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_563.1 s3_b17_l8_k272_574.2 (by decide)
private theorem s3_b17_l8_k272_576 : OddCensus 618970019642690137449562112 3617663830479078452107765 ∧ GridScore 10000000 618970019642690137449562112 19436959 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_563.1 s3_b17_l8_k272_575.2 (by decide)
private theorem s3_b17_l8_k272_577 : OddCensus 696341272098026404630757376 4098035718226213076238561 ∧ GridScore 10000000 696341272098026404630757376 19444316 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_565.1 s3_b17_l8_k272_576.2 (by decide)
private theorem s3_b17_l8_k272_578 : OddCensus 773712524553362671811952640 4607890275718971721451511 ∧ GridScore 10000000 773712524553362671811952640 19450934 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_566.1 s3_b17_l8_k272_577.2 (by decide)
private theorem s3_b17_l8_k272_579 : OddCensus 851083777008698938993147904 4863563571261907814740276 ∧ GridScore 10000000 851083777008698938993147904 19456649 :=
  checked_bundle (m:=86) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_569.1 s3_b17_l8_k272_578.2 (by decide)
private theorem s3_b17_l8_k272_580 : OddCensus 928455029464035206174343168 5152308046610678965622979 ∧ GridScore 10000000 928455029464035206174343168 19461694 :=
  checked_bundle (m:=86) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_570.1 s3_b17_l8_k272_579.2 (by decide)
private theorem s3_b17_l8_k272_581 : OddCensus 1005826281919371473355538432 5836142089873168236556796 ∧ GridScore 10000000 1005826281919371473355538432 19466530 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_569.1 s3_b17_l8_k272_580.2 (by decide)
private theorem s3_b17_l8_k272_582 : OddCensus 1083197534374707740536733696 6332851705230425197014004 ∧ GridScore 10000000 1083197534374707740536733696 19471028 :=
  checked_bundle (m:=85) (d:=53) (J:=3) (z:=5) s3_b17_l8_k272_567.1 s3_b17_l8_k272_581.2 (by decide)
private theorem s3_b17_l8_k272_583 : OddCensus 1160568786830044007717928960 6708038902033528415302438 ∧ GridScore 10000000 1160568786830044007717928960 19475157 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_571.1 s3_b17_l8_k272_582.2 (by decide)
private theorem s3_b17_l8_k272_584 : OddCensus 1237940039285380274899124224 7121980624049300865927830 ∧ GridScore 10000000 1237940039285380274899124224 19478993 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_571.1 s3_b17_l8_k272_583.2 (by decide)
private theorem s3_b17_l8_k272_585 : OddCensus 1392682544196052809261514752 7767931523106040158433195 ∧ GridScore 10000000 1392682544196052809261514752 19485966 :=
  checked_bundle (m:=85) (d:=53) (J:=3) (z:=5) s3_b17_l8_k272_570.1 s3_b17_l8_k272_584.2 (by decide)
private theorem s3_b17_l8_k272_586 : OddCensus 1547425049106725343623905280 8827991922367188696295378 ∧ GridScore 10000000 1547425049106725343623905280 19492305 :=
  checked_bundle (m:=85) (d:=53) (J:=3) (z:=5) s3_b17_l8_k272_571.1 s3_b17_l8_k272_585.2 (by decide)
private theorem s3_b17_l8_k272_587 : OddCensus 1702167554017397877986295808 9697516674223840595360209 ∧ GridScore 10000000 1702167554017397877986295808 19498003 :=
  checked_bundle (m:=86) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_577.1 s3_b17_l8_k272_586.2 (by decide)
private theorem s3_b17_l8_k272_588 : OddCensus 1856910058928070412348686336 10089772564439762435781513 ∧ GridScore 10000000 1856910058928070412348686336 19502943 :=
  checked_bundle (m:=87) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_570.1 s3_b17_l8_k272_587.2 (by decide)
private theorem s3_b17_l8_k272_589 : OddCensus 2011652563838742946711076864 11432763838718866470658912 ∧ GridScore 10000000 2011652563838742946711076864 19507680 :=
  checked_bundle (m:=85) (d:=53) (J:=3) (z:=5) s3_b17_l8_k272_574.1 s3_b17_l8_k272_588.2 (by decide)
private theorem s3_b17_l8_k272_590 : OddCensus 2166395068749415481073467392 11862914766258942213642336 ∧ GridScore 10000000 2166395068749415481073467392 19511893 :=
  checked_bundle (m:=86) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_579.1 s3_b17_l8_k272_589.2 (by decide)
private theorem s3_b17_l8_k272_591 : OddCensus 2321137573660088015435857920 12643270421302703372726165 ∧ GridScore 10000000 2321137573660088015435857920 19515784 :=
  checked_bundle (m:=85) (d:=53) (J:=3) (z:=5) s3_b17_l8_k272_576.1 s3_b17_l8_k272_590.2 (by decide)
private theorem s3_b17_l8_k272_592 : OddCensus 2475880078570760549798248448 13889202496734093716136147 ∧ GridScore 10000000 2475880078570760549798248448 19519524 :=
  checked_bundle (m:=83) (d:=52) (J:=3) (z:=5) s3_b17_l8_k272_579.1 s3_b17_l8_k272_591.2 (by decide)
private theorem s3_b17_l8_k272_593 : OddCensus 2785365088392105618523029504 14732073139226866475696476 ∧ GridScore 10000000 2785365088392105618523029504 19526136 :=
  checked_bundle (m:=86) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_582.1 s3_b17_l8_k272_592.2 (by decide)
private theorem s3_b17_l8_k272_594 : OddCensus 3094850098213450687247810560 16921072297045149024390714 ∧ GridScore 10000000 3094850098213450687247810560 19532211 :=
  checked_bundle (m:=86) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_584.1 s3_b17_l8_k272_593.2 (by decide)
private theorem s3_b17_l8_k272_595 : OddCensus 3404335108034795755972591616 17891002180661214992120060 ∧ GridScore 10000000 3404335108034795755972591616 19537467 :=
  checked_bundle (m:=88) (d:=55) (J:=3) (z:=5) s3_b17_l8_k272_581.1 s3_b17_l8_k272_594.2 (by decide)
private theorem s3_b17_l8_k272_596 : OddCensus 3713820117856140824697372672 18387711796018471952577268 ∧ GridScore 10000000 3713820117856140824697372672 19541969 :=
  checked_bundle (m:=88) (d:=55) (J:=3) (z:=5) s3_b17_l8_k272_582.1 s3_b17_l8_k272_595.2 (by decide)
private theorem s3_b17_l8_k272_597 : OddCensus 4023305127677485893422153728 21426824073361850614319086 ∧ GridScore 10000000 4023305127677485893422153728 19546408 :=
  checked_bundle (m:=86) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_586.1 s3_b17_l8_k272_596.2 (by decide)
private theorem s3_b17_l8_k272_598 : OddCensus 4332790137498830962146934784 23657339110139100047943545 ∧ GridScore 10000000 4332790137498830962146934784 19550609 :=
  checked_bundle (m:=86) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_587.1 s3_b17_l8_k272_597.2 (by decide)
private theorem s3_b17_l8_k272_599 : OddCensus 4642275147320176030871715840 24088474954433831233585633 ∧ GridScore 10000000 4642275147320176030871715840 19554316 :=
  checked_bundle (m:=86) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_588.1 s3_b17_l8_k272_598.2 (by decide)
private theorem s3_b17_l8_k272_600 : OddCensus 4951760157141521099596496896 26831336467712342148243444 ∧ GridScore 10000000 4951760157141521099596496896 19557929 :=
  checked_bundle (m:=86) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_589.1 s3_b17_l8_k272_599.2 (by decide)
private theorem s3_b17_l8_k272_601 : OddCensus 5570730176784211237046059008 28661357634251824771007280 ∧ GridScore 10000000 5570730176784211237046059008 19564361 :=
  checked_bundle (m:=86) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_590.1 s3_b17_l8_k272_600.2 (by decide)
private theorem s3_b17_l8_k272_602 : OddCensus 6189700196426901374495621120 33408893763736838678385576 ∧ GridScore 10000000 6189700196426901374495621120 19570359 :=
  checked_bundle (m:=89) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_593.1 s3_b17_l8_k272_601.2 (by decide)
private theorem s3_b17_l8_k272_603 : OddCensus 6808670216069591511945183232 35542484020294959981785440 ∧ GridScore 10000000 6808670216069591511945183232 19575580 :=
  checked_bundle (m:=88) (d:=55) (J:=3) (z:=5) s3_b17_l8_k272_589.1 s3_b17_l8_k272_602.2 (by decide)
private theorem s3_b17_l8_k272_604 : OddCensus 7427640235712281649394745344 35972634947835035724768864 ∧ GridScore 10000000 7427640235712281649394745344 19579983 :=
  checked_bundle (m:=88) (d:=55) (J:=3) (z:=5) s3_b17_l8_k272_590.1 s3_b17_l8_k272_603.2 (by decide)
private theorem s3_b17_l8_k272_605 : OddCensus 8046610255354971786844307456 42079856644955663515217346 ∧ GridScore 10000000 8046610255354971786844307456 19584341 :=
  checked_bundle (m:=86) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_594.1 s3_b17_l8_k272_604.2 (by decide)
private theorem s3_b17_l8_k272_606 : OddCensus 8665580274997661924293869568 44026352723704210605044307 ∧ GridScore 10000000 8665580274997661924293869568 19588250 :=
  checked_bundle (m:=88) (d:=55) (J:=3) (z:=5) s3_b17_l8_k272_592.1 s3_b17_l8_k272_605.2 (by decide)
private theorem s3_b17_l8_k272_607 : OddCensus 9284550294640352061743431680 46385116576006609548185508 ∧ GridScore 10000000 9284550294640352061743431680 19591819 :=
  checked_bundle (m:=86) (d:=54) (J:=3) (z:=5) s3_b17_l8_k272_596.1 s3_b17_l8_k272_606.2 (by decide)
private theorem s3_b17_l8_k272_608 : OddCensus 9903520314283042199192993792 51672570046904058351977195 ∧ GridScore 10000000 9903520314283042199192993792 19595298 :=
  checked_bundle (m:=89) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_598.1 s3_b17_l8_k272_607.2 (by decide)
private theorem s3_b17_l8_k272_609 : OddCensus 11141460353568422474092118016 54055582453025355258809852 ∧ GridScore 10000000 11141460353568422474092118016 19601363 :=
  checked_bundle (m:=88) (d:=55) (J:=3) (z:=5) s3_b17_l8_k272_595.1 s3_b17_l8_k272_608.2 (by decide)
private theorem s3_b17_l8_k272_610 : OddCensus 12379400392853802748991242240 60579722113776635597048692 ∧ GridScore 10000000 12379400392853802748991242240 19606801 :=
  checked_bundle (m:=88) (d:=55) (J:=3) (z:=5) s3_b17_l8_k272_596.1 s3_b17_l8_k272_609.2 (by decide)
private theorem s3_b17_l8_k272_611 : OddCensus 13617340432139183023890366464 68662020025823784373405310 ∧ GridScore 10000000 13617340432139183023890366464 19611844 :=
  checked_bundle (m:=90) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_594.1 s3_b17_l8_k272_610.2 (by decide)
private theorem s3_b17_l8_k272_612 : OddCensus 14855280471424563298789490688 69631949909439850341134656 ∧ GridScore 10000000 14855280471424563298789490688 19616106 :=
  checked_bundle (m:=90) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_595.1 s3_b17_l8_k272_611.2 (by decide)
private theorem s3_b17_l8_k272_613 : OddCensus 16093220510709943573688614912 78335345362980041633620321 ∧ GridScore 10000000 16093220510709943573688614912 19620163 :=
  checked_bundle (m:=88) (d:=55) (J:=3) (z:=5) s3_b17_l8_k272_599.1 s3_b17_l8_k272_612.2 (by decide)
private theorem s3_b17_l8_k272_614 : OddCensus 17331160549995323848587739136 82664686509109966231491614 ∧ GridScore 10000000 17331160549995323848587739136 19623833 :=
  checked_bundle (m:=89) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_604.1 s3_b17_l8_k272_613.2 (by decide)
private theorem s3_b17_l8_k272_615 : OddCensus 18569100589280704123486863360 88935658088192058548823600 ∧ GridScore 10000000 18569100589280704123486863360 19627255 :=
  checked_bundle (m:=88) (d:=55) (J:=3) (z:=5) s3_b17_l8_k272_601.1 s3_b17_l8_k272_614.2 (by decide)
private theorem s3_b17_l8_k272_616 : OddCensus 19807040628566084398385987584 99710624263071095833983528 ∧ GridScore 10000000 19807040628566084398385987584 19630612 :=
  checked_bundle (m:=88) (d:=55) (J:=3) (z:=5) s3_b17_l8_k272_602.1 s3_b17_l8_k272_615.2 (by decide)
private theorem s3_b17_l8_k272_617 : OddCensus 22282920707136844948184236032 107703031920433974960044495 ∧ GridScore 10000000 22282920707136844948184236032 19636654 :=
  checked_bundle (m:=89) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_608.1 s3_b17_l8_k272_616.2 (by decide)
private theorem s3_b17_l8_k272_618 : OddCensus 24758800785707605497982484480 119424454638810257968221702 ∧ GridScore 10000000 24758800785707605497982484480 19642014 :=
  checked_bundle (m:=89) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_609.1 s3_b17_l8_k272_617.2 (by decide)
private theorem s3_b17_l8_k272_619 : OddCensus 27234680864278366047780732928 124544234334105318344485023 ∧ GridScore 10000000 27234680864278366047780732928 19646588 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_606.1 s3_b17_l8_k272_618.2 (by decide)
private theorem s3_b17_l8_k272_620 : OddCensus 29710560942849126597578981376 132190451657305166091417911 ∧ GridScore 10000000 29710560942849126597578981376 19650633 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_608.1 s3_b17_l8_k272_619.2 (by decide)
private theorem s3_b17_l8_k272_621 : OddCensus 32186441021419887147377229824 152707712836118659285506260 ∧ GridScore 10000000 32186441021419887147377229824 19654587 :=
  checked_bundle (m:=89) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_611.1 s3_b17_l8_k272_620.2 (by decide)
private theorem s3_b17_l8_k272_622 : OddCensus 34662321099990647697175478272 162757755612793810884291044 ∧ GridScore 10000000 34662321099990647697175478272 19658199 :=
  checked_bundle (m:=89) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_612.1 s3_b17_l8_k272_621.2 (by decide)
private theorem s3_b17_l8_k272_623 : OddCensus 37138201178561408246973726720 171719448485529902647065821 ∧ GridScore 10000000 37138201178561408246973726720 19661502 :=
  checked_bundle (m:=89) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_613.1 s3_b17_l8_k272_622.2 (by decide)
private theorem s3_b17_l8_k272_624 : OddCensus 39614081257132168796771975168 185387199943914813346281664 ∧ GridScore 10000000 39614081257132168796771975168 19664622 :=
  checked_bundle (m:=89) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_614.1 s3_b17_l8_k272_623.2 (by decide)
private theorem s3_b17_l8_k272_625 : OddCensus 44565841414273689896368472064 206895413233239964399020983 ∧ GridScore 10000000 44565841414273689896368472064 19670426 :=
  checked_bundle (m:=90) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_608.1 s3_b17_l8_k272_624.2 (by decide)
private theorem s3_b17_l8_k272_626 : OddCensus 49517601571415210995964968960 232372561135078481541238720 ∧ GridScore 10000000 49517601571415210995964968960 19675641 :=
  checked_bundle (m:=88) (d:=55) (J:=3) (z:=5) s3_b17_l8_k272_612.1 s3_b17_l8_k272_625.2 (by decide)
private theorem s3_b17_l8_k272_627 : OddCensus 54469361728556732095561465856 243700449729912181710373046 ∧ GridScore 10000000 54469361728556732095561465856 19680116 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_614.1 s3_b17_l8_k272_626.2 (by decide)
private theorem s3_b17_l8_k272_628 : OddCensus 59421121885698253195157962752 256811670825738432576825735 ∧ GridScore 10000000 59421121885698253195157962752 19684045 :=
  checked_bundle (m:=92) (d:=58) (J:=3) (z:=5) s3_b17_l8_k272_620.1 s3_b17_l8_k272_627.2 (by decide)
private theorem s3_b17_l8_k272_629 : OddCensus 64372882042839774294754459648 292377322535499167698397811 ∧ GridScore 10000000 64372882042839774294754459648 19687830 :=
  checked_bundle (m:=89) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_619.1 s3_b17_l8_k272_628.2 (by decide)
private theorem s3_b17_l8_k272_630 : OddCensus 69324642199981295394350956544 308997735946436744308646285 ∧ GridScore 10000000 69324642199981295394350956544 19691259 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_617.1 s3_b17_l8_k272_629.2 (by decide)
private theorem s3_b17_l8_k272_631 : OddCensus 74276402357122816493947453440 337040084006873218378693301 ∧ GridScore 10000000 74276402357122816493947453440 19694501 :=
  checked_bundle (m:=90) (d:=56) (J:=3) (z:=5) s3_b17_l8_k272_613.1 s3_b17_l8_k272_630.2 (by decide)
private theorem s3_b17_l8_k272_632 : OddCensus 79228162514264337593543950336 364960974911040809928968499 ∧ GridScore 10000000 79228162514264337593543950336 19697572 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_619.1 s3_b17_l8_k272_631.2 (by decide)
private theorem s3_b17_l8_k272_633 : OddCensus 89131682828547379792736944128 373744096488508489309740059 ∧ GridScore 10000000 89131682828547379792736944128 19702814 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_620.1 s3_b17_l8_k272_632.2 (by decide)
private theorem s3_b17_l8_k272_634 : OddCensus 99035203142830421991929937920 434520298472522536373548766 ∧ GridScore 10000000 99035203142830421991929937920 19707690 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_621.1 s3_b17_l8_k272_633.2 (by decide)
private theorem s3_b17_l8_k272_635 : OddCensus 108938723457113464191122931712 470584730636720444400694539 ∧ GridScore 10000000 108938723457113464191122931712 19712010 :=
  checked_bundle (m:=93) (d:=58) (J:=3) (z:=5) s3_b17_l8_k272_619.1 s3_b17_l8_k272_634.2 (by decide)
private theorem s3_b17_l8_k272_636 : OddCensus 118842243771396506390315925504 478230947959920292147627427 ∧ GridScore 10000000 118842243771396506390315925504 19715669 :=
  checked_bundle (m:=93) (d:=58) (J:=3) (z:=5) s3_b17_l8_k272_620.1 s3_b17_l8_k272_635.2 (by decide)
private theorem s3_b17_l8_k272_637 : OddCensus 128745764085679548589508919296 569225880480044949226504205 ∧ GridScore 10000000 128745764085679548589508919296 19719354 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_625.1 s3_b17_l8_k272_636.2 (by decide)
private theorem s3_b17_l8_k272_638 : OddCensus 138649284399962590788701913088 608347917030977671462385891 ∧ GridScore 10000000 138649284399962590788701913088 19722730 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_625.1 s3_b17_l8_k272_637.2 (by decide)
private theorem s3_b17_l8_k272_639 : OddCensus 148552804714245632987894906880 634961969187084020238442300 ∧ GridScore 10000000 148552804714245632987894906880 19725784 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_626.1 s3_b17_l8_k272_638.2 (by decide)
private theorem s3_b17_l8_k272_640 : OddCensus 158456325028528675187087900672 686548798587118274277296984 ∧ GridScore 10000000 158456325028528675187087900672 19728673 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_627.1 s3_b17_l8_k272_639.2 (by decide)
private theorem s3_b17_l8_k272_641 : OddCensus 178263365657094759585473888256 739918960488145079013470031 ∧ GridScore 10000000 178263365657094759585473888256 19733862 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_628.1 s3_b17_l8_k272_640.2 (by decide)
private theorem s3_b17_l8_k272_642 : OddCensus 198070406285660843983859875840 854865589554039090240644151 ∧ GridScore 10000000 198070406285660843983859875840 19738658 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_629.1 s3_b17_l8_k272_641.2 (by decide)
private theorem s3_b17_l8_k272_643 : OddCensus 217877446914226928382245863424 902854749704855767688184389 ∧ GridScore 10000000 217877446914226928382245863424 19742802 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_632.1 s3_b17_l8_k272_642.2 (by decide)
private theorem s3_b17_l8_k272_644 : OddCensus 237684487542793012780631851008 911637871282323447068955949 ∧ GridScore 10000000 237684487542793012780631851008 19746289 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_633.1 s3_b17_l8_k272_643.2 (by decide)
private theorem s3_b17_l8_k272_645 : OddCensus 257491528171359097179017838592 1097268126727850627330867831 ∧ GridScore 10000000 257491528171359097179017838592 19749841 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_633.1 s3_b17_l8_k272_644.2 (by decide)
private theorem s3_b17_l8_k272_646 : OddCensus 277298568799925181577403826176 1138663971787319012834426861 ∧ GridScore 10000000 277298568799925181577403826176 19753000 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_633.1 s3_b17_l8_k272_645.2 (by decide)
private theorem s3_b17_l8_k272_647 : OddCensus 297105609428491265975789813760 1239699114576533613767955926 ∧ GridScore 10000000 297105609428491265975789813760 19755981 :=
  checked_bundle (m:=91) (d:=57) (J:=3) (z:=5) s3_b17_l8_k272_634.1 s3_b17_l8_k272_646.2 (by decide)
private theorem s3_b17_l8_k272_648 : OddCensus 316912650057057350374175801344 1285071610150642728786451262 ∧ GridScore 10000000 316912650057057350374175801344 19758685 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_636.1 s3_b17_l8_k272_647.2 (by decide)
private theorem s3_b17_l8_k272_649 : OddCensus 356526731314189519170947776512 1411865585396353867478368607 ∧ GridScore 10000000 356526731314189519170947776512 19763636 :=
  checked_bundle (m:=93) (d:=58) (J:=3) (z:=5) s3_b17_l8_k272_633.1 s3_b17_l8_k272_648.2 (by decide)
private theorem s3_b17_l8_k272_650 : OddCensus 396140812571321687967719751680 1645662035531675477570282072 ∧ GridScore 10000000 396140812571321687967719751680 19768252 :=
  checked_bundle (m:=93) (d:=58) (J:=3) (z:=5) s3_b17_l8_k272_634.1 s3_b17_l8_k272_649.2 (by decide)
private theorem s3_b17_l8_k272_651 : OddCensus 435754893828453856764491726848 1743366905520435022434759311 ∧ GridScore 10000000 435754893828453856764491726848 19772253 :=
  checked_bundle (m:=95) (d:=60) (J:=3) (z:=5) s3_b17_l8_k272_644.1 s3_b17_l8_k272_650.2 (by decide)
private theorem s3_b17_l8_k272_652 : OddCensus 475368975085586025561263702016 1815706510075774994531901811 ∧ GridScore 10000000 475368975085586025561263702016 19775726 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_641.1 s3_b17_l8_k272_651.2 (by decide)
private theorem s3_b17_l8_k272_653 : OddCensus 514983056342718194358035677184 2126408113841813016479447027 ∧ GridScore 10000000 514983056342718194358035677184 19779167 :=
  checked_bundle (m:=93) (d:=58) (J:=3) (z:=5) s3_b17_l8_k272_637.1 s3_b17_l8_k272_652.2 (by decide)
private theorem s3_b17_l8_k272_654 : OddCensus 554597137599850363154807652352 2199600026538576484638683876 ∧ GridScore 10000000 554597137599850363154807652352 19782218 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_642.1 s3_b17_l8_k272_653.2 (by decide)
private theorem s3_b17_l8_k272_655 : OddCensus 594211218856982531951579627520 2365164450700159650519489880 ∧ GridScore 10000000 594211218856982531951579627520 19785062 :=
  checked_bundle (m:=93) (d:=58) (J:=3) (z:=5) s3_b17_l8_k272_639.1 s3_b17_l8_k272_654.2 (by decide)
private theorem s3_b17_l8_k272_656 : OddCensus 633825300114114700748351602688 2517757155437225414829982355 ∧ GridScore 10000000 633825300114114700748351602688 19787711 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_644.1 s3_b17_l8_k272_655.2 (by decide)
private theorem s3_b17_l8_k272_657 : OddCensus 713053462628379038341895553024 2710949451109295500608515501 ∧ GridScore 10000000 713053462628379038341895553024 19792464 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_645.1 s3_b17_l8_k272_656.2 (by decide)
private theorem s3_b17_l8_k272_658 : OddCensus 792281625142643375935439503360 3122327326354885965925211541 ∧ GridScore 10000000 792281625142643375935439503360 19796843 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_647.1 s3_b17_l8_k272_657.2 (by decide)
private theorem s3_b17_l8_k272_659 : OddCensus 871509787656907713528983453696 3226173468930668634226026221 ∧ GridScore 10000000 871509787656907713528983453696 19800545 :=
  checked_bundle (m:=96) (d:=60) (J:=3) (z:=5) s3_b17_l8_k272_644.1 s3_b17_l8_k272_658.2 (by decide)
private theorem s3_b17_l8_k272_660 : OddCensus 950737950171172051122527404032 3411803724376195814487938103 ∧ GridScore 10000000 950737950171172051122527404032 19803808 :=
  checked_bundle (m:=96) (d:=60) (J:=3) (z:=5) s3_b17_l8_k272_645.1 s3_b17_l8_k272_659.2 (by decide)
private theorem s3_b17_l8_k272_661 : OddCensus 1029966112685436388716071354368 4066184022103842787486753577 ∧ GridScore 10000000 1029966112685436388716071354368 19807098 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_650.1 s3_b17_l8_k272_660.2 (by decide)
private theorem s3_b17_l8_k272_662 : OddCensus 1109194275199700726309615304704 4327568869274207360849740258 ∧ GridScore 10000000 1109194275199700726309615304704 19810100 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_650.1 s3_b17_l8_k272_661.2 (by decide)
private theorem s3_b17_l8_k272_663 : OddCensus 1188422437713965063903159255040 4432835779489509811230838761 ∧ GridScore 10000000 1188422437713965063903159255040 19812765 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_651.1 s3_b17_l8_k272_662.2 (by decide)
private theorem s3_b17_l8_k272_664 : OddCensus 1267650600228229401496703205376 4774122271441757262207589206 ∧ GridScore 10000000 1267650600228229401496703205376 19815276 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_652.1 s3_b17_l8_k272_663.2 (by decide)
private theorem s3_b17_l8_k272_665 : OddCensus 1426106925256758076683791106048 5353770762604702763034742367 ∧ GridScore 10000000 1426106925256758076683791106048 19819969 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_653.1 s3_b17_l8_k272_664.2 (by decide)
private theorem s3_b17_l8_k272_666 : OddCensus 1584563250285286751870879006720 6122858834030321449317379846 ∧ GridScore 10000000 1584563250285286751870879006720 19824263 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_655.1 s3_b17_l8_k272_665.2 (by decide)
private theorem s3_b17_l8_k272_667 : OddCensus 1743019575313815427057966907392 6304915869766554630928281135 ∧ GridScore 10000000 1743019575313815427057966907392 19827881 :=
  checked_bundle (m:=97) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_657.1 s3_b17_l8_k272_666.2 (by decide)
private theorem s3_b17_l8_k272_668 : OddCensus 1901475900342344102245054808064 6716293745012145096244977175 ∧ GridScore 10000000 1901475900342344102245054808064 19831093 :=
  checked_bundle (m:=97) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_658.1 s3_b17_l8_k272_667.2 (by decide)
private theorem s3_b17_l8_k272_669 : OddCensus 2059932225370872777432142708736 7952768166945098062559611318 ∧ GridScore 10000000 2059932225370872777432142708736 19834311 :=
  checked_bundle (m:=96) (d:=60) (J:=3) (z:=5) s3_b17_l8_k272_654.1 s3_b17_l8_k272_668.2 (by decide)
private theorem s3_b17_l8_k272_670 : OddCensus 2218388550399401452619230609408 8151503444821022618412165560 ∧ GridScore 10000000 2218388550399401452619230609408 19837138 :=
  checked_bundle (m:=96) (d:=60) (J:=3) (z:=5) s3_b17_l8_k272_655.1 s3_b17_l8_k272_669.2 (by decide)
private theorem s3_b17_l8_k272_671 : OddCensus 2376844875427930127806318510080 8605111216868818211818185121 ∧ GridScore 10000000 2376844875427930127806318510080 19839724 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_659.1 s3_b17_l8_k272_670.2 (by decide)
private theorem s3_b17_l8_k272_672 : OddCensus 2535301200456458802993406410752 9321073206881617444322691629 ∧ GridScore 10000000 2535301200456458802993406410752 19842176 :=
  checked_bundle (m:=94) (d:=59) (J:=3) (z:=5) s3_b17_l8_k272_660.1 s3_b17_l8_k272_671.2 (by decide)
private theorem s3_b17_l8_k272_673 : OddCensus 2852213850513516153367582212096 10065934119299921527396422357 ∧ GridScore 10000000 2852213850513516153367582212096 19846588 :=
  checked_bundle (m:=96) (d:=60) (J:=3) (z:=5) s3_b17_l8_k272_658.1 s3_b17_l8_k272_672.2 (by decide)
private theorem s3_b17_l8_k272_674 : OddCensus 3169126500570573503741758013440 11327048060699876789275772173 ∧ GridScore 10000000 3169126500570573503741758013440 19850560 :=
  checked_bundle (m:=96) (d:=60) (J:=3) (z:=5) s3_b17_l8_k272_659.1 s3_b17_l8_k272_673.2 (by decide)
private theorem s3_b17_l8_k272_675 : OddCensus 3486039150627630854115933814784 12541703599919221023674273635 ∧ GridScore 10000000 3486039150627630854115933814784 19854158 :=
  checked_bundle (m:=97) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_665.1 s3_b17_l8_k272_674.2 (by decide)
private theorem s3_b17_l8_k272_676 : OddCensus 3802951800684688204490109616128 13052961983025591583393308601 ∧ GridScore 10000000 3802951800684688204490109616128 19857279 :=
  checked_bundle (m:=98) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_658.1 s3_b17_l8_k272_675.2 (by decide)
private theorem s3_b17_l8_k272_677 : OddCensus 4119864450741745554864285417472 14742979058691760703056556482 ∧ GridScore 10000000 4119864450741745554864285417472 19860262 :=
  checked_bundle (m:=96) (d:=60) (J:=3) (z:=5) s3_b17_l8_k272_662.1 s3_b17_l8_k272_676.2 (by decide)
private theorem s3_b17_l8_k272_678 : OddCensus 4436777100798802905238461218816 15701209791655292922044391260 ∧ GridScore 10000000 4436777100798802905238461218816 19862985 :=
  checked_bundle (m:=97) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_668.1 s3_b17_l8_k272_677.2 (by decide)
private theorem s3_b17_l8_k272_679 : OddCensus 4753689750855860255612637020160 16926448750846428698820093727 ∧ GridScore 10000000 4753689750855860255612637020160 19865529 :=
  checked_bundle (m:=96) (d:=60) (J:=3) (z:=5) s3_b17_l8_k272_665.1 s3_b17_l8_k272_678.2 (by decide)
private theorem s3_b17_l8_k272_680 : OddCensus 5070602400912917605986812821504 18083716549670601292398628863 ∧ GridScore 10000000 5070602400912917605986812821504 19867907 :=
  checked_bundle (m:=96) (d:=60) (J:=3) (z:=5) s3_b17_l8_k272_665.1 s3_b17_l8_k272_679.2 (by decide)
private theorem s3_b17_l8_k272_681 : OddCensus 5704427701027032306735164424192 19387010472840595602777482023 ∧ GridScore 10000000 5704427701027032306735164424192 19872156 :=
  checked_bundle (m:=97) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_671.1 s3_b17_l8_k272_680.2 (by decide)
private theorem s3_b17_l8_k272_682 : OddCensus 6338253001141147007483516026880 22473494199590629551056024801 ∧ GridScore 10000000 6338253001141147007483516026880 19876096 :=
  checked_bundle (m:=96) (d:=60) (J:=3) (z:=5) s3_b17_l8_k272_667.1 s3_b17_l8_k272_681.2 (by decide)
private theorem s3_b17_l8_k272_683 : OddCensus 6972078301255261708231867629568 23634205262262369513703337088 ∧ GridScore 10000000 6972078301255261708231867629568 19879486 :=
  checked_bundle (m:=99) (d:=62) (J:=3) (z:=5) s3_b17_l8_k272_670.1 s3_b17_l8_k272_682.2 (by decide)
private theorem s3_b17_l8_k272_684 : OddCensus 7605903601369376408980219232256 24087813034310165107109356649 ∧ GridScore 10000000 7605903601369376408980219232256 19882366 :=
  checked_bundle (m:=99) (d:=62) (J:=3) (z:=5) s3_b17_l8_k272_671.1 s3_b17_l8_k272_683.2 (by decide)
private theorem s3_b17_l8_k272_685 : OddCensus 8239728901483491109728570834944 28714552483876887110113218988 ∧ GridScore 10000000 8239728901483491109728570834944 19885271 :=
  checked_bundle (m:=97) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_675.1 s3_b17_l8_k272_684.2 (by decide)
private theorem s3_b17_l8_k272_686 : OddCensus 8873554201597605810476922437632 30593199394528097489810352705 ∧ GridScore 10000000 8873554201597605810476922437632 19887924 :=
  checked_bundle (m:=96) (d:=60) (J:=3) (z:=5) s3_b17_l8_k272_671.1 s3_b17_l8_k272_685.2 (by decide)
private theorem s3_b17_l8_k272_687 : OddCensus 9507379501711720511225274040320 32712811151978056354655384652 ∧ GridScore 10000000 9507379501711720511225274040320 19890382 :=
  checked_bundle (m:=97) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_677.1 s3_b17_l8_k272_686.2 (by decide)
private theorem s3_b17_l8_k272_688 : OddCensus 10141204801825835211973625643008 34509794361306685919815267469 ∧ GridScore 10000000 10141204801825835211973625643008 19892651 :=
  checked_bundle (m:=97) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_677.1 s3_b17_l8_k272_687.2 (by decide)
private theorem s3_b17_l8_k272_689 : OddCensus 11408855402054064613470328848384 38397015186880935064222476301 ∧ GridScore 10000000 11408855402054064613470328848384 19896858 :=
  checked_bundle (m:=98) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_671.1 s3_b17_l8_k272_688.2 (by decide)
private theorem s3_b17_l8_k272_690 : OddCensus 12676506002282294014967032053760 43787934168171881050294722307 ∧ GridScore 10000000 12676506002282294014967032053760 19900697 :=
  checked_bundle (m:=96) (d:=60) (J:=3) (z:=5) s3_b17_l8_k272_675.1 s3_b17_l8_k272_689.2 (by decide)
private theorem s3_b17_l8_k272_691 : OddCensus 13944156602510523416463735259136 46341758612770039080175724278 ∧ GridScore 10000000 13944156602510523416463735259136 19904021 :=
  checked_bundle (m:=97) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_681.1 s3_b17_l8_k272_690.2 (by decide)
private theorem s3_b17_l8_k272_692 : OddCensus 15211807202738752817960438464512 47651489318115806413312328138 ∧ GridScore 10000000 15211807202738752817960438464512 19906869 :=
  checked_bundle (m:=100) (d:=63) (J:=3) (z:=5) s3_b17_l8_k272_683.1 s3_b17_l8_k272_691.2 (by decide)
private theorem s3_b17_l8_k272_693 : OddCensus 16479457802966982219457141669888 55929583557182888003288042741 ∧ GridScore 10000000 16479457802966982219457141669888 19909698 :=
  checked_bundle (m:=97) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_683.1 s3_b17_l8_k272_692.2 (by decide)
private theorem s3_b17_l8_k272_694 : OddCensus 17747108403195211620953844875264 58093765016443962841005410843 ∧ GridScore 10000000 17747108403195211620953844875264 19912217 :=
  checked_bundle (m:=99) (d:=62) (J:=3) (z:=5) s3_b17_l8_k272_681.1 s3_b17_l8_k272_693.2 (by decide)
private theorem s3_b17_l8_k272_695 : OddCensus 19014759003423441022450548080640 64396152342045288790397041782 ∧ GridScore 10000000 19014759003423441022450548080640 19914637 :=
  checked_bundle (m:=98) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_677.1 s3_b17_l8_k272_694.2 (by decide)
private theorem s3_b17_l8_k272_696 : OddCensus 20282409603651670423947251286016 68197863616111923860337455909 ∧ GridScore 10000000 20282409603651670423947251286016 19916879 :=
  checked_bundle (m:=97) (d:=61) (J:=3) (z:=5) s3_b17_l8_k272_685.1 s3_b17_l8_k272_695.2 (by decide)
private theorem s3_b17_l8_k272_697 : OddCensus 22817710804108129226940657696768 70082310714586410199576851672 ∧ GridScore 10000000 22817710804108129226940657696768 19920719 :=
  checked_bundle (m:=99) (d:=62) (J:=3) (z:=5) s3_b17_l8_k272_683.1 s3_b17_l8_k272_696.2 (by decide)
private theorem s3_b17_l8_k272_698 : OddCensus 25353012004564588029934064107520 82904008844921601243632319336 ∧ GridScore 10000000 25353012004564588029934064107520 19924353 :=
  checked_bundle (m:=99) (d:=62) (J:=3) (z:=5) s3_b17_l8_k272_685.1 s3_b17_l8_k272_697.2 (by decide)
private theorem s3_b17_l8_k272_699 : OddCensus 27888313205021046832927470518272 88982376680079651478186306755 ∧ GridScore 10000000 27888313205021046832927470518272 19927544 :=
  checked_bundle (m:=101) (d:=63) (J:=3) (z:=5) s3_b17_l8_k272_682.1 s3_b17_l8_k272_698.2 (by decide)
private theorem s3_b17_l8_k272_700 : OddCensus 30423614405477505635920876929024 90143087742751391440833619042 ∧ GridScore 10000000 30423614405477505635920876929024 19930238 :=
  checked_bundle (m:=101) (d:=63) (J:=3) (z:=5) s3_b17_l8_k272_683.1 s3_b17_l8_k272_699.2 (by decide)
private theorem s3_b17_l8_k272_701 : OddCensus 32958915605933964438914283339776 104181952539792746948625539345 ∧ GridScore 10000000 32958915605933964438914283339776 19932873 :=
  checked_bundle (m:=99) (d:=62) (J:=3) (z:=5) s3_b17_l8_k272_688.1 s3_b17_l8_k272_700.2 (by decide)
private theorem s3_b17_l8_k272_702 : OddCensus 35494216806390423241907689750528 115589630944683161291503432256 ∧ GridScore 10000000 35494216806390423241907689750528 19935379 :=
  checked_bundle (m:=99) (d:=62) (J:=3) (z:=5) s3_b17_l8_k272_689.1 s3_b17_l8_k272_701.2 (by decide)
private theorem s3_b17_l8_k272_703 : OddCensus 38029518006846882044901096161280 121201443255378615526750579947 ∧ GridScore 10000000 38029518006846882044901096161280 19937656 :=
  checked_bundle (m:=99) (d:=62) (J:=3) (z:=5) s3_b17_l8_k272_690.1 s3_b17_l8_k272_702.2 (by decide)
private theorem s3_b17_l8_k272_704 : OddCensus 40564819207303340847894502572032 128942794164099288974396165711 ∧ GridScore 10000000 40564819207303340847894502572032 19939776 :=
  checked_bundle (m:=99) (d:=62) (J:=3) (z:=5) s3_b17_l8_k272_690.1 s3_b17_l8_k272_703.2 (by decide)
private theorem s3_b17_l8_k272_705 : OddCensus 45635421608216258453881315393536 139237969517418120451922753446 ∧ GridScore 10000000 45635421608216258453881315393536 19943590 :=
  checked_bundle (m:=99) (d:=62) (J:=3) (z:=5) s3_b17_l8_k272_691.1 s3_b17_l8_k272_704.2 (by decide)
private theorem s3_b17_l8_k272_706 : OddCensus 50706024009129176059868128215040 161673948423581296579848752987 ∧ GridScore 10000000 50706024009129176059868128215040 19947133 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_694.1 s3_b17_l8_k272_705.2 (by decide)
private theorem s3_b17_l8_k272_707 : OddCensus 55776626410042093665854941036544 167976335749182622529240383926 ∧ GridScore 10000000 55776626410042093665854941036544 19950145 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_695.1 s3_b17_l8_k272_706.2 (by decide)
private theorem s3_b17_l8_k272_708 : OddCensus 60847228810955011271841753858048 173662494121723743938420193816 ∧ GridScore 10000000 60847228810955011271841753858048 19952740 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_697.1 s3_b17_l8_k272_707.2 (by decide)
private theorem s3_b17_l8_k272_709 : OddCensus 65917831211867928877828566679552 198220865994091857489074078767 ∧ GridScore 10000000 65917831211867928877828566679552 19955246 :=
  checked_bundle (m:=100) (d:=63) (J:=3) (z:=5) s3_b17_l8_k272_700.1 s3_b17_l8_k272_708.2 (by decide)
private theorem s3_b17_l8_k272_710 : OddCensus 70988433612780846483815379501056 217167977980279205704842981188 ∧ GridScore 10000000 70988433612780846483815379501056 19957600 :=
  checked_bundle (m:=99) (d:=62) (J:=3) (z:=5) s3_b17_l8_k272_697.1 s3_b17_l8_k272_709.2 (by decide)
private theorem s3_b17_l8_k272_711 : OddCensus 76059036013693764089802192322560 235676051223950345789548387506 ∧ GridScore 10000000 76059036013693764089802192322560 19959814 :=
  checked_bundle (m:=100) (d:=63) (J:=3) (z:=5) s3_b17_l8_k272_702.1 s3_b17_l8_k272_710.2 (by decide)
private theorem s3_b17_l8_k272_712 : OddCensus 81129638414606681695789005144064 244352651790785652086451319971 ∧ GridScore 10000000 81129638414606681695789005144064 19961822 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_699.1 s3_b17_l8_k272_711.2 (by decide)
private theorem s3_b17_l8_k272_713 : OddCensus 91270843216432516907762630787072 269608958156053475980967697534 ∧ GridScore 10000000 91270843216432516907762630787072 19965515 :=
  checked_bundle (m:=101) (d:=63) (J:=3) (z:=5) s3_b17_l8_k272_697.1 s3_b17_l8_k272_712.2 (by decide)
private theorem s3_b17_l8_k272_714 : OddCensus 101412048018258352119736256430080 313198427075250930035056354973 ∧ GridScore 10000000 101412048018258352119736256430080 19968947 :=
  checked_bundle (m:=99) (d:=62) (J:=3) (z:=5) s3_b17_l8_k272_701.1 s3_b17_l8_k272_713.2 (by decide)
private theorem s3_b17_l8_k272_715 : OddCensus 111553252820084187331709882073088 328361810069653283004437264235 ∧ GridScore 10000000 111553252820084187331709882073088 19971891 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_703.1 s3_b17_l8_k272_714.2 (by decide)
private theorem s3_b17_l8_k272_716 : OddCensus 121694457621910022543683507716096 346398336331692787929609437734 ∧ GridScore 10000000 121694457621910022543683507716096 19974479 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_705.1 s3_b17_l8_k272_715.2 (by decide)
private theorem s3_b17_l8_k272_717 : OddCensus 131835662423735857755657133359104 389433058904951990112919887835 ∧ GridScore 10000000 131835662423735857755657133359104 19976941 :=
  checked_bundle (m:=101) (d:=63) (J:=3) (z:=5) s3_b17_l8_k272_700.1 s3_b17_l8_k272_716.2 (by decide)
private theorem s3_b17_l8_k272_718 : OddCensus 141976867225561692967630759002112 420624406941424630926957108347 ∧ GridScore 10000000 141976867225561692967630759002112 19979220 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_706.1 s3_b17_l8_k272_717.2 (by decide)
private theorem s3_b17_l8_k272_719 : OddCensus 152118072027387528179604384645120 448134043347128270927154842026 ∧ GridScore 10000000 152118072027387528179604384645120 19981325 :=
  checked_bundle (m:=101) (d:=63) (J:=3) (z:=5) s3_b17_l8_k272_702.1 s3_b17_l8_k272_718.2 (by decide)
private theorem s3_b17_l8_k272_720 : OddCensus 162259276829213363391578010288128 477245381273670910795114089264 ∧ GridScore 10000000 162259276829213363391578010288128 19983286 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_707.1 s3_b17_l8_k272_719.2 (by decide)
private theorem s3_b17_l8_k272_721 : OddCensus 182541686432865033815525261574144 508961416215503858705604105199 ∧ GridScore 10000000 182541686432865033815525261574144 19986772 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_709.1 s3_b17_l8_k272_720.2 (by decide)
private theorem s3_b17_l8_k272_722 : OddCensus 202824096036516704239472512860160 579698619905259873790794678692 ∧ GridScore 10000000 202824096036516704239472512860160 19989948 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_710.1 s3_b17_l8_k272_721.2 (by decide)
private theorem s3_b17_l8_k272_723 : OddCensus 223106505640168374663419764146176 619117876172199187639853284984 ∧ GridScore 10000000 223106505640168374663419764146176 19992723 :=
  checked_bundle (m:=104) (d:=65) (J:=3) (z:=5) s3_b17_l8_k272_708.1 s3_b17_l8_k272_722.2 (by decide)
private theorem s3_b17_l8_k272_724 : OddCensus 243388915243820045087367015432192 643676248044567301190507169935 ∧ GridScore 10000000 243388915243820045087367015432192 19995128 :=
  checked_bundle (m:=104) (d:=65) (J:=3) (z:=5) s3_b17_l8_k272_709.1 s3_b17_l8_k272_723.2 (by decide)
private theorem s3_b17_l8_k272_725 : OddCensus 263671324847471715511314266718208 735719783488171477805762737182 ∧ GridScore 10000000 263671324847471715511314266718208 19997454 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_713.1 s3_b17_l8_k272_724.2 (by decide)
private theorem s3_b17_l8_k272_726 : OddCensus 283953734451123385935261518004224 829627839414013885778616744599 ∧ GridScore 10000000 283953734451123385935261518004224 19999702 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_714.1 s3_b17_l8_k272_725.2 (by decide)
private theorem s3_b17_l8_k272_727 : OddCensus 304236144054775056359208769290240 846262727105339951698653974955 ∧ GridScore 10000000 304236144054775056359208769290240 20001689 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_715.1 s3_b17_l8_k272_726.2 (by decide)
private theorem s3_b17_l8_k272_728 : OddCensus 324518553658426726783156020576256 898052818808908618568075646027 ∧ GridScore 10000000 324518553658426726783156020576256 20003534 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_715.1 s3_b17_l8_k272_727.2 (by decide)
private theorem s3_b17_l8_k272_729 : OddCensus 365083372865730067631050523148288 1010914159347775992545979940699 ∧ GridScore 10000000 365083372865730067631050523148288 20006996 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_717.1 s3_b17_l8_k272_728.2 (by decide)
private theorem s3_b17_l8_k272_730 : OddCensus 405648192073033408478945025720320 1144214186094462254148204182261 ∧ GridScore 10000000 405648192073033408478945025720320 20010131 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_718.1 s3_b17_l8_k272_729.2 (by decide)
private theorem s3_b17_l8_k272_731 : OddCensus 446213011280336749326839528292352 1201995126685476683810400420247 ∧ GridScore 10000000 446213011280336749326839528292352 20012825 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_721.1 s3_b17_l8_k272_730.2 (by decide)
private theorem s3_b17_l8_k272_732 : OddCensus 486777830487640090174734030864384 1272732330375232698895590993740 ∧ GridScore 10000000 486777830487640090174734030864384 20015202 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_722.1 s3_b17_l8_k272_731.2 (by decide)
private theorem s3_b17_l8_k272_733 : OddCensus 527342649694943431022628533436416 1439711562182816149404537863401 ∧ GridScore 10000000 527342649694943431022628533436416 20017478 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_721.1 s3_b17_l8_k272_732.2 (by decide)
private theorem s3_b17_l8_k272_734 : OddCensus 567907468902246771870523036008448 1561772498473316880180737569946 ∧ GridScore 10000000 567907468902246771870523036008448 20019594 :=
  checked_bundle (m:=104) (d:=65) (J:=3) (z:=5) s3_b17_l8_k272_719.1 s3_b17_l8_k272_733.2 (by decide)
private theorem s3_b17_l8_k272_735 : OddCensus 608472288109550112718417538580480 1654919710243572525028286706424 ∧ GridScore 10000000 608472288109550112718417538580480 20021537 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_723.1 s3_b17_l8_k272_734.2 (by decide)
private theorem s3_b17_l8_k272_736 : OddCensus 649037107316853453566312041152512 1757028388953786145816473727474 ∧ GridScore 10000000 649037107316853453566312041152512 20023342 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_723.1 s3_b17_l8_k272_735.2 (by decide)
private theorem s3_b17_l8_k272_737 : OddCensus 730166745731460135262101046296576 1916064766056686204895093952196 ∧ GridScore 10000000 730166745731460135262101046296576 20026623 :=
  checked_bundle (m:=104) (d:=65) (J:=3) (z:=5) s3_b17_l8_k272_722.1 s3_b17_l8_k272_736.2 (by decide)
private theorem s3_b17_l8_k272_738 : OddCensus 811296384146066816957890051440640 2178211713348863240594869104072 ∧ GridScore 10000000 811296384146066816957890051440640 20029607 :=
  checked_bundle (m:=104) (d:=65) (J:=3) (z:=5) s3_b17_l8_k272_723.1 s3_b17_l8_k272_737.2 (by decide)
private theorem s3_b17_l8_k272_739 : OddCensus 892426022560673498653679056584704 2396981580287721642755572570795 ∧ GridScore 10000000 892426022560673498653679056584704 20032293 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_729.1 s3_b17_l8_k272_738.2 (by decide)
private theorem s3_b17_l8_k272_740 : OddCensus 973555660975280180349468061728768 2490330072908625293885652943838 ∧ GridScore 10000000 973555660975280180349468061728768 20034619 :=
  checked_bundle (m:=106) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_722.1 s3_b17_l8_k272_739.2 (by decide)
private theorem s3_b17_l8_k272_741 : OddCensus 1054685299389886862045257066872832 2823567368972679332975738428219 ∧ GridScore 10000000 1054685299389886862045257066872832 20036850 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_729.1 s3_b17_l8_k272_740.2 (by decide)
private theorem s3_b17_l8_k272_742 : OddCensus 1135814937804493543741046072016896 2934579402860408746572391207867 ∧ GridScore 10000000 1135814937804493543741046072016896 20038838 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_731.1 s3_b17_l8_k272_741.2 (by decide)
private theorem s3_b17_l8_k272_743 : OddCensus 1216944576219100225436835077160960 3125329729061285837075241101867 ∧ GridScore 10000000 1216944576219100225436835077160960 20040673 :=
  checked_bundle (m:=104) (d:=65) (J:=3) (z:=5) s3_b17_l8_k272_728.1 s3_b17_l8_k272_742.2 (by decide)
private theorem s3_b17_l8_k272_744 : OddCensus 1298074214633706907132624082305024 3428969069938929359195532276343 ∧ GridScore 10000000 1298074214633706907132624082305024 20042435 :=
  checked_bundle (m:=102) (d:=64) (J:=3) (z:=5) s3_b17_l8_k272_731.1 s3_b17_l8_k272_743.2 (by decide)
private theorem s3_b17_l8_k272_745 : OddCensus 1460333491462920270524202092593152 3640873629883235355495126515090 ∧ GridScore 10000000 1460333491462920270524202092593152 20045552 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_734.1 s3_b17_l8_k272_744.2 (by decide)
private theorem s3_b17_l8_k272_746 : OddCensus 1622592768292133633915780102881280 4182646375598691033683260830142 ∧ GridScore 10000000 1622592768292133633915780102881280 20048417 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_736.1 s3_b17_l8_k272_745.2 (by decide)
private theorem s3_b17_l8_k272_747 : OddCensus 1784852045121346997307358113169408 4423397810623774833588398499757 ∧ GridScore 10000000 1784852045121346997307358113169408 20050896 :=
  checked_bundle (m:=107) (d:=67) (J:=3) (z:=5) s3_b17_l8_k272_733.1 s3_b17_l8_k272_746.2 (by decide)
private theorem s3_b17_l8_k272_748 : OddCensus 1947111321950560360698936123457536 4545458746914275564364598206302 ∧ GridScore 10000000 1947111321950560360698936123457536 20053019 :=
  checked_bundle (m:=107) (d:=67) (J:=3) (z:=5) s3_b17_l8_k272_734.1 s3_b17_l8_k272_747.2 (by decide)
private theorem s3_b17_l8_k272_749 : OddCensus 2109370598779773724090514133745664 5296863410463740953566452521788 ∧ GridScore 10000000 2109370598779773724090514133745664 20055112 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_738.1 s3_b17_l8_k272_748.2 (by decide)
private theorem s3_b17_l8_k272_750 : OddCensus 2271629875608987087482092144033792 5852344262324987097432293235100 ∧ GridScore 10000000 2271629875608987087482092144033792 20057094 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_739.1 s3_b17_l8_k272_749.2 (by decide)
private theorem s3_b17_l8_k272_751 : OddCensus 2433889152438200450873670154321920 5955498625258489419409634519078 ∧ GridScore 10000000 2433889152438200450873670154321920 20058842 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_740.1 s3_b17_l8_k272_750.2 (by decide)
private theorem s3_b17_l8_k272_752 : OddCensus 2596148429267413814265248164610048 6635252776557529871052118160983 ∧ GridScore 10000000 2596148429267413814265248164610048 20060546 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_741.1 s3_b17_l8_k272_751.2 (by decide)
private theorem s3_b17_l8_k272_753 : OddCensus 2920666982925840541048404185186304 7092781665680245697201169098155 ∧ GridScore 10000000 2920666982925840541048404185186304 20063582 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_742.1 s3_b17_l8_k272_752.2 (by decide)
private theorem s3_b17_l8_k272_754 : OddCensus 3245185536584267267831560205762560 8270399172916140464081845570744 ∧ GridScore 10000000 3245185536584267267831560205762560 20066414 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_744.1 s3_b17_l8_k272_753.2 (by decide)
private theorem s3_b17_l8_k272_755 : OddCensus 3569704090242693994614716226338816 8790939865854596701343459700931 ∧ GridScore 10000000 3569704090242693994614716226338816 20068877 :=
  checked_bundle (m:=107) (d:=67) (J:=3) (z:=5) s3_b17_l8_k272_741.1 s3_b17_l8_k272_754.2 (by decide)
private theorem s3_b17_l8_k272_756 : OddCensus 3894222643901120721397872246915072 8901951899742326114940112480579 ∧ GridScore 10000000 3894222643901120721397872246915072 20070956 :=
  checked_bundle (m:=107) (d:=67) (J:=3) (z:=5) s3_b17_l8_k272_742.1 s3_b17_l8_k272_755.2 (by decide)
private theorem s3_b17_l8_k272_757 : OddCensus 4218741197559547448181028267491328 10410143899515847788779166754639 ∧ GridScore 10000000 4218741197559547448181028267491328 20073013 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_746.1 s3_b17_l8_k272_756.2 (by decide)
private theorem s3_b17_l8_k272_758 : OddCensus 4543259751217974174964184288067584 10888184691041326069655183867233 ∧ GridScore 10000000 4543259751217974174964184288067584 20074857 :=
  checked_bundle (m:=107) (d:=67) (J:=3) (z:=5) s3_b17_l8_k272_744.1 s3_b17_l8_k272_757.2 (by decide)
private theorem s3_b17_l8_k272_759 : OddCensus 4867778304876400901747340308643840 11475795851614003815412561356782 ∧ GridScore 10000000 4867778304876400901747340308643840 20076541 :=
  checked_bundle (m:=105) (d:=66) (J:=3) (z:=5) s3_b17_l8_k272_748.1 s3_b17_l8_k272_758.2 (by decide)
private theorem s3_b17_l8_k272_760 : OddCensus 5192296858534827628530496329220096 12808534845403315170465161699983 ∧ GridScore 10000000 5192296858534827628530496329220096 20078186 :=
  checked_bundle (m:=108) (d:=68) (J:=3) (z:=5) s3_b17_l8_k272_750.1 s3_b17_l8_k272_759.2 (by decide)
private theorem s3_b17_l8_k272_761 : OddCensus 5841333965851681082096808370372608 13374456555946650886139980408825 ∧ GridScore 10000000 5841333965851681082096808370372608 20081049 :=
  checked_bundle (m:=107) (d:=67) (J:=3) (z:=5) s3_b17_l8_k272_747.1 s3_b17_l8_k272_760.2 (by decide)
private theorem s3_b17_l8_k272_762 : OddCensus 6490371073168534535663120411525120 14988360616457630959008110433548 ∧ GridScore 10000000 6490371073168534535663120411525120 20083615 :=
  checked_bundle (m:=107) (d:=67) (J:=3) (z:=5) s3_b17_l8_k272_748.1 s3_b17_l8_k272_761.2 (by decide)
private theorem s3_b17_l8_k272_763 : OddCensus 7139408180485387989229432452677632 16994418102722190131671063863794 ∧ GridScore 10000000 7139408180485387989229432452677632 20085996 :=
  checked_bundle (m:=109) (d:=68) (J:=3) (z:=5) s3_b17_l8_k272_746.1 s3_b17_l8_k272_762.2 (by decide)
private theorem s3_b17_l8_k272_764 : OddCensus 7788445287802241442795744493830144 17235169537747273931576201533409 ∧ GridScore 10000000 7788445287802241442795744493830144 20088008 :=
  checked_bundle (m:=109) (d:=68) (J:=3) (z:=5) s3_b17_l8_k272_747.1 s3_b17_l8_k272_763.2 (by decide)
private theorem s3_b17_l8_k272_765 : OddCensus 8437482395119094896362056534982656 19382086743242803498237007382680 ∧ GridScore 10000000 8437482395119094896362056534982656 20089923 :=
  checked_bundle (m:=107) (d:=67) (J:=3) (z:=5) s3_b17_l8_k272_751.1 s3_b17_l8_k272_764.2 (by decide)
private theorem s3_b17_l8_k272_766 : OddCensus 9086519502435948349928368576135168 20495602871539539569994893255384 ∧ GridScore 10000000 9086519502435948349928368576135168 20091659 :=
  checked_bundle (m:=108) (d:=68) (J:=3) (z:=5) s3_b17_l8_k272_756.1 s3_b17_l8_k272_765.2 (by decide)
private theorem s3_b17_l8_k272_767 : OddCensus 9735556609752801803494680617287680 22011212907885039118120472279935 ∧ GridScore 10000000 9735556609752801803494680617287680 20093274 :=
  checked_bundle (m:=107) (d:=67) (J:=3) (z:=5) s3_b17_l8_k272_753.1 s3_b17_l8_k272_766.2 (by decide)
private theorem s3_b17_l8_k272_768 : OddCensus 10384593717069655257060992658440192 24680673539341413227093079070702 ∧ GridScore 10000000 10384593717069655257060992658440192 20094859 :=
  checked_bundle (m:=107) (d:=67) (J:=3) (z:=5) s3_b17_l8_k272_754.1 s3_b17_l8_k272_767.2 (by decide)
private theorem s3_b17_l8_k272_769 : OddCensus 11682667931703362164193616740745216 26693057356500348806446623519067 ∧ GridScore 10000000 11682667931703362164193616740745216 20097716 :=
  checked_bundle (m:=107) (d:=67) (J:=3) (z:=5) s3_b17_l8_k272_755.1 s3_b17_l8_k272_768.2 (by decide)
private theorem s3_b17_l8_k272_770 : OddCensus 12980742146337069071326240823050240 29605567916462749723216673493552 ∧ GridScore 10000000 12980742146337069071326240823050240 20100251 :=
  checked_bundle (m:=108) (d:=68) (J:=3) (z:=5) s3_b17_l8_k272_761.1 s3_b17_l8_k272_769.2 (by decide)
private theorem s3_b17_l8_k272_771 : OddCensus 14278816360970775978458864905355264 31461915466772252564031624719196 ∧ GridScore 10000000 14278816360970775978458864905355264 20102455 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_759.1 s3_b17_l8_k272_770.2 (by decide)
private theorem s3_b17_l8_k272_772 : OddCensus 15576890575604482885591488987660288 32794654460561563919084225062397 ∧ GridScore 10000000 15576890575604482885591488987660288 20104369 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_760.1 s3_b17_l8_k272_771.2 (by decide)
private theorem s3_b17_l8_k272_773 : OddCensus 16874964790238189792724113069965312 38103741286982258150674806928058 ∧ GridScore 10000000 16874964790238189792724113069965312 20106251 :=
  checked_bundle (m:=108) (d:=68) (J:=3) (z:=5) s3_b17_l8_k272_764.1 s3_b17_l8_k272_772.2 (by decide)
private theorem s3_b17_l8_k272_774 : OddCensus 18173039004871896699856737152270336 40357105923742250828039051273089 ∧ GridScore 10000000 18173039004871896699856737152270336 20107960 :=
  checked_bundle (m:=108) (d:=68) (J:=3) (z:=5) s3_b17_l8_k272_764.1 s3_b17_l8_k272_773.2 (by decide)
private theorem s3_b17_l8_k272_775 : OddCensus 19471113219505603606989361234575360 42569388686837230408346568932290 ∧ GridScore 10000000 19471113219505603606989361234575360 20109522 :=
  checked_bundle (m:=108) (d:=68) (J:=3) (z:=5) s3_b17_l8_k272_765.1 s3_b17_l8_k272_774.2 (by decide)
private theorem s3_b17_l8_k272_776 : OddCensus 20769187434139310514121985316880384 46001635009493409171115410959955 ∧ GridScore 10000000 20769187434139310514121985316880384 20110999 :=
  checked_bundle (m:=108) (d:=68) (J:=3) (z:=5) s3_b17_l8_k272_766.1 s3_b17_l8_k272_775.2 (by decide)
private theorem s3_b17_l8_k272_777 : OddCensus 23365335863406724328387233481490432 51243850026773812464428570800939 ∧ GridScore 10000000 23365335863406724328387233481490432 20113741 :=
  checked_bundle (m:=109) (d:=68) (J:=3) (z:=5) s3_b17_l8_k272_760.1 s3_b17_l8_k272_776.2 (by decide)
private theorem s3_b17_l8_k272_778 : OddCensus 25961484292674138142652481646100480 57514933891700216168058320124215 ∧ GridScore 10000000 25961484292674138142652481646100480 20116203 :=
  checked_bundle (m:=107) (d:=67) (J:=3) (z:=5) s3_b17_l8_k272_764.1 s3_b17_l8_k272_777.2 (by decide)
private theorem s3_b17_l8_k272_779 : OddCensus 28557632721941551956917729810710528 61983452138201536615358599004763 ∧ GridScore 10000000 28557632721941551956917729810710528 20118374 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_767.1 s3_b17_l8_k272_778.2 (by decide)
private theorem s3_b17_l8_k272_780 : OddCensus 31153781151208965771182977975320576 63829843440390048698570607071613 ∧ GridScore 10000000 31153781151208965771182977975320576 20120237 :=
  checked_bundle (m:=111) (d:=70) (J:=3) (z:=5) s3_b17_l8_k272_772.1 s3_b17_l8_k272_779.2 (by decide)
private theorem s3_b17_l8_k272_781 : OddCensus 33749929580476379585448226139930624 74225722255601816091338033416165 ∧ GridScore 10000000 33749929580476379585448226139930624 20122070 :=
  checked_bundle (m:=107) (d:=67) (J:=3) (z:=5) s3_b17_l8_k272_767.1 s3_b17_l8_k272_780.2 (by decide)
private theorem s3_b17_l8_k272_782 : OddCensus 36346078009743793399713474304540672 76658356394395970677994281925102 ∧ GridScore 10000000 36346078009743793399713474304540672 20123693 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_769.1 s3_b17_l8_k272_781.2 (by decide)
private theorem s3_b17_l8_k272_783 : OddCensus 38942226439011207213978722469150720 83440945378860298988176022550940 ∧ GridScore 10000000 38942226439011207213978722469150720 20125224 :=
  checked_bundle (m:=109) (d:=68) (J:=3) (z:=5) s3_b17_l8_k272_765.1 s3_b17_l8_k272_782.2 (by decide)
private theorem s3_b17_l8_k272_784 : OddCensus 41538374868278621028243970633760768 90960347370718784608927809940470 ∧ GridScore 10000000 41538374868278621028243970633760768 20126684 :=
  checked_bundle (m:=109) (d:=68) (J:=3) (z:=5) s3_b17_l8_k272_766.1 s3_b17_l8_k272_783.2 (by decide)
private theorem s3_b17_l8_k272_785 : OddCensus 46730671726813448656774466962980864 92753013306036310164941415149639 ∧ GridScore 10000000 46730671726813448656774466962980864 20129166 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_772.1 s3_b17_l8_k272_784.2 (by decide)
private theorem s3_b17_l8_k272_786 : OddCensus 51922968585348276285304963292200960 108055159940036128770841528696507 ∧ GridScore 10000000 51922968585348276285304963292200960 20131479 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_773.1 s3_b17_l8_k272_785.2 (by decide)
private theorem s3_b17_l8_k272_787 : OddCensus 57115265443883103913835459621421056 117372417265488397305173605402756 ∧ GridScore 10000000 57115265443883103913835459621421056 20133535 :=
  checked_bundle (m:=112) (d:=70) (J:=3) (z:=5) s3_b17_l8_k272_771.1 s3_b17_l8_k272_786.2 (by decide)
private theorem s3_b17_l8_k272_788 : OddCensus 62307562302417931542365955950641152 118705156259277708660226205745957 ∧ GridScore 10000000 62307562302417931542365955950641152 20135267 :=
  checked_bundle (m:=112) (d:=70) (J:=3) (z:=5) s3_b17_l8_k272_772.1 s3_b17_l8_k272_787.2 (by decide)
private theorem s3_b17_l8_k272_789 : OddCensus 67499859160952759170896452279861248 141181388294985931833214355931802 ∧ GridScore 10000000 67499859160952759170896452279861248 20137010 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_777.1 s3_b17_l8_k272_788.2 (by decide)
private theorem s3_b17_l8_k272_790 : OddCensus 72692156019487586799426948609081344 150887943695526433757439784513652 ∧ GridScore 10000000 72692156019487586799426948609081344 20138607 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_777.1 s3_b17_l8_k272_789.2 (by decide)
private theorem s3_b17_l8_k272_791 : OddCensus 77884452878022414427957444938301440 157445531967491459911153636936285 ∧ GridScore 10000000 77884452878022414427957444938301440 20140051 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_778.1 s3_b17_l8_k272_790.2 (by decide)
private theorem s3_b17_l8_k272_792 : OddCensus 83076749736557242056487941267521536 171907110021571904732763447498040 ∧ GridScore 10000000 83076749736557242056487941267521536 20141431 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_779.1 s3_b17_l8_k272_791.2 (by decide)
private theorem s3_b17_l8_k272_793 : OddCensus 93461343453626897313548933925961728 183746561131339541190284987246097 ∧ GridScore 10000000 93461343453626897313548933925961728 20143889 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_780.1 s3_b17_l8_k272_792.2 (by decide)
private theorem s3_b17_l8_k272_794 : OddCensus 103845937170696552570609926584401920 213842055154670934881587373853706 ∧ GridScore 10000000 103845937170696552570609926584401920 20146178 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_781.1 s3_b17_l8_k272_793.2 (by decide)
private theorem s3_b17_l8_k272_795 : OddCensus 114230530887766207827670919242842112 224845313927225953874846374068966 ∧ GridScore 10000000 114230530887766207827670919242842112 20148147 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_784.1 s3_b17_l8_k272_794.2 (by decide)
private theorem s3_b17_l8_k272_796 : OddCensus 124615124604835863084731911901282304 226637979862543479430859979278135 ∧ GridScore 10000000 124615124604835863084731911901282304 20149801 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_785.1 s3_b17_l8_k272_795.2 (by decide)
private theorem s3_b17_l8_k272_797 : OddCensus 134999718321905518341792904559722496 272341585435421926452428882312008 ∧ GridScore 10000000 134999718321905518341792904559722496 20151483 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_785.1 s3_b17_l8_k272_796.2 (by decide)
private theorem s3_b17_l8_k272_798 : OddCensus 145384312038975173598853897218162688 282621149650039673276822517092572 ∧ GridScore 10000000 145384312038975173598853897218162688 20152979 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_785.1 s3_b17_l8_k272_797.2 (by decide)
private theorem s3_b17_l8_k272_799 : OddCensus 155768905756044828855914889876602880 307916356091618616257032162320647 ∧ GridScore 10000000 155768905756044828855914889876602880 20154391 :=
  checked_bundle (m:=110) (d:=69) (J:=3) (z:=5) s3_b17_l8_k272_786.1 s3_b17_l8_k272_798.2 (by decide)
private theorem s3_b17_l8_k272_800 : OddCensus 166153499473114484112975882535043072 319532606094038462559104051938701 ∧ GridScore 10000000 166153499473114484112975882535043072 20155674 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_788.1 s3_b17_l8_k272_799.2 (by decide)
private theorem s3_b17_l8_k272_801 : OddCensus 186922686907253794627097867851923456 350484518702184744388367357200319 ∧ GridScore 10000000 186922686907253794627097867851923456 20158018 :=
  checked_bundle (m:=112) (d:=70) (J:=3) (z:=5) s3_b17_l8_k272_785.1 s3_b17_l8_k272_800.2 (by decide)
private theorem s3_b17_l8_k272_802 : OddCensus 207691874341393105141219853168803840 408741916235542635364838461088967 ∧ GridScore 10000000 207691874341393105141219853168803840 20160205 :=
  checked_bundle (m:=112) (d:=70) (J:=3) (z:=5) s3_b17_l8_k272_786.1 s3_b17_l8_k272_801.2 (by decide)
private theorem s3_b17_l8_k272_803 : OddCensus 228461061775532415655341838485684224 434357283780783916505938802969391 ∧ GridScore 10000000 228461061775532415655341838485684224 20162107 :=
  checked_bundle (m:=114) (d:=72) (J:=3) (z:=5) s3_b17_l8_k272_796.1 s3_b17_l8_k272_802.2 (by decide)
private theorem s3_b17_l8_k272_804 : OddCensus 249230249209671726169463823802564608 451516494244353879722122115503089 ∧ GridScore 10000000 249230249209671726169463823802564608 20163754 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_793.1 s3_b17_l8_k272_803.2 (by decide)
private theorem s3_b17_l8_k272_805 : OddCensus 269999436643811036683585809119444992 527778646389208583168353269007822 ∧ GridScore 10000000 269999436643811036683585809119444992 20165383 :=
  checked_bundle (m:=112) (d:=70) (J:=3) (z:=5) s3_b17_l8_k272_789.1 s3_b17_l8_k272_804.2 (by decide)
private theorem s3_b17_l8_k272_806 : OddCensus 290768624077950347197707794436325376 559557730318493877039642784390206 ∧ GridScore 10000000 290768624077950347197707794436325376 20166864 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_795.1 s3_b17_l8_k272_805.2 (by decide)
private theorem s3_b17_l8_k272_807 : OddCensus 311537811512089657711829779753205760 586998040961072183616863540354085 ∧ GridScore 10000000 311537811512089657711829779753205760 20168210 :=
  checked_bundle (m:=112) (d:=70) (J:=3) (z:=5) s3_b17_l8_k272_791.1 s3_b17_l8_k272_806.2 (by decide)
private theorem s3_b17_l8_k272_808 : OddCensus 332306998946228968225951765070086144 626381186273006832539951008211594 ∧ GridScore 10000000 332306998946228968225951765070086144 20169467 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_796.1 s3_b17_l8_k272_807.2 (by decide)
private theorem s3_b17_l8_k272_809 : OddCensus 373845373814507589254195735703846912 684276049319561181074578209478060 ∧ GridScore 10000000 373845373814507589254195735703846912 20171755 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_798.1 s3_b17_l8_k272_808.2 (by decide)
private theorem s3_b17_l8_k272_810 : OddCensus 415383748682786210282439706337607680 776513739039393708687747136770383 ∧ GridScore 10000000 415383748682786210282439706337607680 20173833 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_799.1 s3_b17_l8_k272_809.2 (by decide)
private theorem s3_b17_l8_k272_811 : OddCensus 456922123551064831310683676971368448 802729017953050050783484966099817 ∧ GridScore 10000000 456922123551064831310683676971368448 20175590 :=
  checked_bundle (m:=115) (d:=72) (J:=3) (z:=5) s3_b17_l8_k272_796.1 s3_b17_l8_k272_810.2 (by decide)
private theorem s3_b17_l8_k272_812 : OddCensus 498460498419343452338927647605129216 858712187740546244629447503914254 ∧ GridScore 10000000 498460498419343452338927647605129216 20177157 :=
  checked_bundle (m:=115) (d:=72) (J:=3) (z:=5) s3_b17_l8_k272_798.1 s3_b17_l8_k272_811.2 (by decide)
private theorem s3_b17_l8_k272_813 : OddCensus 539998873287622073367171618238889984 1011224265739824897061471999667199 ∧ GridScore 10000000 539998873287622073367171618238889984 20178718 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_802.1 s3_b17_l8_k272_812.2 (by decide)
private theorem s3_b17_l8_k272_814 : OddCensus 581537248155900694395415588872650752 1098770916737843048317671333586392 ∧ GridScore 10000000 581537248155900694395415588872650752 20180172 :=
  checked_bundle (m:=112) (d:=70) (J:=3) (z:=5) s3_b17_l8_k272_798.1 s3_b17_l8_k272_813.2 (by decide)
private theorem s3_b17_l8_k272_815 : OddCensus 623075623024179315423659559506411520 1103782116563319762835531623611871 ∧ GridScore 10000000 623075623024179315423659559506411520 20181438 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_803.1 s3_b17_l8_k272_814.2 (by decide)
private theorem s3_b17_l8_k272_816 : OddCensus 664613997892457936451903530140172288 1187883810305143310684674218209817 ∧ GridScore 10000000 664613997892457936451903530140172288 20182630 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_804.1 s3_b17_l8_k272_815.2 (by decide)
private theorem s3_b17_l8_k272_817 : OddCensus 747690747629015178508391471407693824 1362867529657536892635154169161182 ∧ GridScore 10000000 747690747629015178508391471407693824 20184909 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_806.1 s3_b17_l8_k272_816.2 (by decide)
private theorem s3_b17_l8_k272_818 : OddCensus 830767497365572420564879412675215360 1522281113597564213789628825801528 ∧ GridScore 10000000 830767497365572420564879412675215360 20186945 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_807.1 s3_b17_l8_k272_817.2 (by decide)
private theorem s3_b17_l8_k272_819 : OddCensus 913844247102129662621367353942736896 1581218202897102547654399409848100 ∧ GridScore 10000000 913844247102129662621367353942736896 20188676 :=
  checked_bundle (m:=116) (d:=73) (J:=3) (z:=5) s3_b17_l8_k272_809.1 s3_b17_l8_k272_818.2 (by decide)
private theorem s3_b17_l8_k272_820 : OddCensus 996920996838686904677855295210258432 1673455892616935075267568337140423 ∧ GridScore 10000000 996920996838686904677855295210258432 20190203 :=
  checked_bundle (m:=116) (d:=73) (J:=3) (z:=5) s3_b17_l8_k272_810.1 s3_b17_l8_k272_819.2 (by decide)
private theorem s3_b17_l8_k272_821 : OddCensus 1079997746575244146734343236477779968 1979566744788900077392349550474818 ∧ GridScore 10000000 1079997746575244146734343236477779968 20191731 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_810.1 s3_b17_l8_k272_820.2 (by decide)
private theorem s3_b17_l8_k272_822 : OddCensus 1163074496311801388790831177745301504 2066608781499273260921513475265799 ∧ GridScore 10000000 1163074496311801388790831177745301504 20193098 :=
  checked_bundle (m:=115) (d:=72) (J:=3) (z:=5) s3_b17_l8_k272_808.1 s3_b17_l8_k272_821.2 (by decide)
private theorem s3_b17_l8_k272_823 : OddCensus 1246151246048358630847319119012823040 2141578683518121743442670607384777 ∧ GridScore 10000000 1246151246048358630847319119012823040 20194326 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_811.1 s3_b17_l8_k272_822.2 (by decide)
private theorem s3_b17_l8_k272_824 : OddCensus 1329227995784915872903807060280344576 2329535126603066951865887045875681 ∧ GridScore 10000000 1329227995784915872903807060280344576 20195495 :=
  checked_bundle (m:=113) (d:=71) (J:=3) (z:=5) s3_b17_l8_k272_812.1 s3_b17_l8_k272_823.2 (by decide)
private theorem s3_b17_l8_k272_825 : OddCensus 1495381495258030357016782942815387648 2504786853310913422745622097235429 ∧ GridScore 10000000 1495381495258030357016782942815387648 20197589 :=
  checked_bundle (m:=115) (d:=72) (J:=3) (z:=5) s3_b17_l8_k272_810.1 s3_b17_l8_k272_824.2 (by decide)
private theorem s3_b17_l8_k272_826 : OddCensus 1661534994731144841129758825350430720 2819047651269823050517672419975704 ∧ GridScore 10000000 1661534994731144841129758825350430720 20199475 :=
  checked_bundle (m:=115) (d:=72) (J:=3) (z:=5) s3_b17_l8_k272_811.1 s3_b17_l8_k272_825.2 (by decide)
private theorem s3_b17_l8_k272_827 : OddCensus 1827688494204259325242734707885473792 3154719080350409055710903482067356 ∧ GridScore 10000000 1827688494204259325242734707885473792 20201202 :=
  checked_bundle (m:=115) (d:=72) (J:=3) (z:=5) s3_b17_l8_k272_812.1 s3_b17_l8_k272_826.2 (by decide)
private theorem s3_b17_l8_k272_828 : OddCensus 1993841993677373809355710590420516864 3249323580668733352402543559118761 ∧ GridScore 10000000 1993841993677373809355710590420516864 20202684 :=
  checked_bundle (m:=117) (d:=73) (J:=3) (z:=5) s3_b17_l8_k272_810.1 s3_b17_l8_k272_827.2 (by decide)
private theorem s3_b17_l8_k272_829 : OddCensus 2159995493150488293468686472955559936 3696191787970599333922344064309440 ∧ GridScore 10000000 2159995493150488293468686472955559936 20204111 :=
  checked_bundle (m:=115) (d:=72) (J:=3) (z:=5) s3_b17_l8_k272_815.1 s3_b17_l8_k272_828.2 (by decide)
private theorem s3_b17_l8_k272_830 : OddCensus 2326148992623602777581662355490603008 3915811276560788491717121338065523 ∧ GridScore 10000000 2326148992623602777581662355490603008 20205406 :=
  checked_bundle (m:=116) (d:=73) (J:=3) (z:=5) s3_b17_l8_k272_820.1 s3_b17_l8_k272_829.2 (by decide)
private theorem s3_b17_l8_k272_831 : OddCensus 2492302492096717261694638238025646080 4243322720110069749398279103269592 ∧ GridScore 10000000 2492302492096717261694638238025646080 20206623 :=
  checked_bundle (m:=115) (d:=72) (J:=3) (z:=5) s3_b17_l8_k272_817.1 s3_b17_l8_k272_830.2 (by decide)
private theorem s3_b17_l8_k272_832 : OddCensus 2658455991569831745807614120560689152 4531368239155323035074591596680433 ∧ GridScore 10000000 2658455991569831745807614120560689152 20207760 :=
  checked_bundle (m:=115) (d:=72) (J:=3) (z:=5) s3_b17_l8_k272_817.1 s3_b17_l8_k272_831.2 (by decide)
private theorem s3_b17_l8_k272_833 : OddCensus 2990762990516060714033565885630775296 4832405144250745843182134208494897 ∧ GridScore 10000000 2990762990516060714033565885630775296 20209780 :=
  checked_bundle (m:=116) (d:=73) (J:=3) (z:=5) s3_b17_l8_k272_823.1 s3_b17_l8_k272_832.2 (by decide)
private theorem s3_b17_l8_k272_834 : OddCensus 3323069989462289682259517650700861440 5605498209778485072793730348466248 ∧ GridScore 10000000 3323069989462289682259517650700861440 20211655 :=
  checked_bundle (m:=115) (d:=72) (J:=3) (z:=5) s3_b17_l8_k272_819.1 s3_b17_l8_k272_833.2 (by decide)
private theorem s3_b17_l8_k272_835 : OddCensus 3655376988408518650485469415770947584 5929801238599071293053484885052611 ∧ GridScore 10000000 3655376988408518650485469415770947584 20213278 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_822.1 s3_b17_l8_k272_834.2 (by decide)
private theorem s3_b17_l8_k272_836 : OddCensus 3987683987354747618711421180841033728 6004771140617919775574642017171589 ∧ GridScore 10000000 3987683987354747618711421180841033728 20214647 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_823.1 s3_b17_l8_k272_835.2 (by decide)
private theorem s3_b17_l8_k272_837 : OddCensus 4319990986300976586937372945911119872 7190958771449345205320098883732536 ∧ GridScore 10000000 4319990986300976586937372945911119872 20216035 :=
  checked_bundle (m:=116) (d:=73) (J:=3) (z:=5) s3_b17_l8_k272_827.1 s3_b17_l8_k272_836.2 (by decide)
private theorem s3_b17_l8_k272_838 : OddCensus 4652297985247205555163324710981206016 7721275363267230996712722524594613 ∧ GridScore 10000000 4652297985247205555163324710981206016 20217312 :=
  checked_bundle (m:=116) (d:=73) (J:=3) (z:=5) s3_b17_l8_k272_828.1 s3_b17_l8_k272_837.2 (by decide)
private theorem s3_b17_l8_k272_839 : OddCensus 4984604984193434523389276476051292160 8180902555858306166821450066159640 ∧ GridScore 10000000 4984604984193434523389276476051292160 20218485 :=
  checked_bundle (m:=116) (d:=73) (J:=3) (z:=5) s3_b17_l8_k272_829.1 s3_b17_l8_k272_838.2 (by decide)
private theorem s3_b17_l8_k272_840 : OddCensus 5316911983139663491615228241121378304 8613836336919520098715629534655922 ∧ GridScore 10000000 5316911983139663491615228241121378304 20219566 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_826.1 s3_b17_l8_k272_839.2 (by decide)
private theorem s3_b17_l8_k272_841 : OddCensus 5981525981032121428067131771261550592 9560008208406140674587059874429911 ∧ GridScore 10000000 5981525981032121428067131771261550592 20221564 :=
  checked_bundle (m:=117) (d:=73) (J:=3) (z:=5) s3_b17_l8_k272_823.1 s3_b17_l8_k272_840.2 (by decide)
private theorem s3_b17_l8_k272_842 : OddCensus 6646139978924579364519035301401722880 10931948094572247768971340804160063 ∧ GridScore 10000000 6646139978924579364519035301401722880 20223392 :=
  checked_bundle (m:=115) (d:=72) (J:=3) (z:=5) s3_b17_l8_k272_827.1 s3_b17_l8_k272_841.2 (by decide)
private theorem s3_b17_l8_k272_843 : OddCensus 7310753976817037300970938831541895168 11559471296082306092530793211270197 ∧ GridScore 10000000 7310753976817037300970938831541895168 20224974 :=
  checked_bundle (m:=116) (d:=73) (J:=3) (z:=5) s3_b17_l8_k272_833.1 s3_b17_l8_k272_842.2 (by decide)
private theorem s3_b17_l8_k272_844 : OddCensus 7975367974709495237422842361682067456 11939149200490578661051023548309007 ∧ GridScore 10000000 7975367974709495237422842361682067456 20226335 :=
  checked_bundle (m:=119) (d:=75) (J:=3) (z:=5) s3_b17_l8_k272_835.1 s3_b17_l8_k272_843.2 (by decide)
private theorem s3_b17_l8_k272_845 : OddCensus 8639981972601953173874745891822239744 13989521635507734403682948652008623 ∧ GridScore 10000000 8639981972601953173874745891822239744 20227685 :=
  checked_bundle (m:=116) (d:=73) (J:=3) (z:=5) s3_b17_l8_k272_835.1 s3_b17_l8_k272_844.2 (by decide)
private theorem s3_b17_l8_k272_846 : OddCensus 9304595970494411110326649421962412032 14490386287000240923512062732961927 ∧ GridScore 10000000 9304595970494411110326649421962412032 20228883 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_833.1 s3_b17_l8_k272_845.2 (by decide)
private theorem s3_b17_l8_k272_847 : OddCensus 9969209968386869046778552952102584320 16060240996117297552496326176051330 ∧ GridScore 10000000 9969209968386869046778552952102584320 20230034 :=
  checked_bundle (m:=117) (d:=73) (J:=3) (z:=5) s3_b17_l8_k272_829.1 s3_b17_l8_k272_846.2 (by decide)
private theorem s3_b17_l8_k272_848 : OddCensus 10633823966279326983230456482242756608 17139258760002567056623918335739139 ∧ GridScore 10000000 10633823966279326983230456482242756608 20231109 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_834.1 s3_b17_l8_k272_847.2 (by decide)
private theorem s3_b17_l8_k272_849 : OddCensus 11963051962064242856134263542523101184 17519378609898465389449399114413047 ∧ GridScore 10000000 11963051962064242856134263542523101184 20232940 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_835.1 s3_b17_l8_k272_848.2 (by decide)
private theorem s3_b17_l8_k272_850 : OddCensus 13292279957849158729038070602803445760 20712132371298638317781998817986378 ∧ GridScore 10000000 13292279957849158729038070602803445760 20234672 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_837.1 s3_b17_l8_k272_849.2 (by decide)
private theorem s3_b17_l8_k272_851 : OddCensus 14621507953634074601941877663083790336 22528688915045541757110368516942903 ∧ GridScore 10000000 14621507953634074601941877663083790336 20236213 :=
  checked_bundle (m:=120) (d:=75) (J:=3) (z:=5) s3_b17_l8_k272_835.1 s3_b17_l8_k272_850.2 (by decide)
private theorem s3_b17_l8_k272_852 : OddCensus 15950735949418990474845684723364134912 22528688915045541757110368516942903 ∧ GridScore 10000000 15950735949418990474845684723364134912 20237497 :=
  checked_bundle (m:=120) (d:=75) (J:=3) (z:=5) s3_b17_l8_k272_835.1 s3_b17_l8_k272_851.2 (by decide)
private theorem s3_b17_l8_k272_853 : OddCensus 17279963945203906347749491783644479488 25998202393868611243309500878696576 ∧ GridScore 10000000 17279963945203906347749491783644479488 20238751 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_840.1 s3_b17_l8_k272_852.2 (by decide)
private theorem s3_b17_l8_k272_854 : OddCensus 18609191940988822220653298843924824064 28820153672829818722681190681276426 ∧ GridScore 10000000 18609191940988822220653298843924824064 20239943 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_841.1 s3_b17_l8_k272_853.2 (by decide)
private theorem s3_b17_l8_k272_855 : OddCensus 19938419936773738093557105904205168640 30247910380071237929631197853094123 ∧ GridScore 10000000 19938419936773738093557105904205168640 20241027 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_842.1 s3_b17_l8_k272_854.2 (by decide)
private theorem s3_b17_l8_k272_856 : OddCensus 21267647932558653966460912964485513216 32179506608621136945697183557987529 ∧ GridScore 10000000 21267647932558653966460912964485513216 20242036 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_842.1 s3_b17_l8_k272_855.2 (by decide)
private theorem s3_b17_l8_k272_857 : OddCensus 23926103924128485712268527085046202368 34738626038681094285322621669991069 ∧ GridScore 10000000 23926103924128485712268527085046202368 20243851 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_843.1 s3_b17_l8_k272_856.2 (by decide)
private theorem s3_b17_l8_k272_858 : OddCensus 26584559915698317458076141205606891520 40397206556984642628352765393351783 ∧ GridScore 10000000 26584559915698317458076141205606891520 20245540 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_846.1 s3_b17_l8_k272_857.2 (by decide)
private theorem s3_b17_l8_k272_859 : OddCensus 29243015907268149203883755326167580672 43046079029986968761464620996128995 ∧ GridScore 10000000 29243015907268149203883755326167580672 20247013 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_848.1 s3_b17_l8_k272_858.2 (by decide)
private theorem s3_b17_l8_k272_860 : OddCensus 31901471898837980949691369446728269824 43426198879882867094290101774802903 ∧ GridScore 10000000 31901471898837980949691369446728269824 20248251 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_849.1 s3_b17_l8_k272_859.2 (by decide)
private theorem s3_b17_l8_k272_861 : OddCensus 34559927890407812695498983567288958976 49570754743557324913099292501596685 ∧ GridScore 10000000 34559927890407812695498983567288958976 20249447 :=
  checked_bundle (m:=119) (d:=75) (J:=3) (z:=5) s3_b17_l8_k272_852.1 s3_b17_l8_k272_860.2 (by decide)
private theorem s3_b17_l8_k272_862 : OddCensus 37218383881977644441306597687849648128 54219706952346546694703127507387761 ∧ GridScore 10000000 37218383881977644441306597687849648128 20250568 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_849.1 s3_b17_l8_k272_861.2 (by decide)
private theorem s3_b17_l8_k272_863 : OddCensus 39876839873547476187114211808410337280 58866893482287355562668883997558406 ∧ GridScore 10000000 39876839873547476187114211808410337280 20251623 :=
  checked_bundle (m:=119) (d:=75) (J:=3) (z:=5) s3_b17_l8_k272_854.1 s3_b17_l8_k272_862.2 (by decide)
private theorem s3_b17_l8_k272_864 : OddCensus 42535295865117307932921825928971026432 61388919320022144314371422507527687 ∧ GridScore 10000000 42535295865117307932921825928971026432 20252586 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_851.1 s3_b17_l8_k272_863.2 (by decide)
private theorem s3_b17_l8_k272_865 : OddCensus 47852207848256971424537054170092404736 67316041639237876781620050010083923 ∧ GridScore 10000000 47852207848256971424537054170092404736 20254345 :=
  checked_bundle (m:=120) (d:=75) (J:=3) (z:=5) s3_b17_l8_k272_849.1 s3_b17_l8_k272_864.2 (by decide)
private theorem s3_b17_l8_k272_866 : OddCensus 53169119831396634916152282411213783040 78151300564715884677091114910818538 ∧ GridScore 10000000 53169119831396634916152282411213783040 20255979 :=
  checked_bundle (m:=118) (d:=74) (J:=3) (z:=5) s3_b17_l8_k272_853.1 s3_b17_l8_k272_865.2 (by decide)
private theorem s3_b17_l8_k272_867 : OddCensus 58486031814536298407767510652335161344 83690608689021965210843620797578633 ∧ GridScore 10000000 58486031814536298407767510652335161344 20257410 :=
  checked_bundle (m:=122) (d:=77) (J:=3) (z:=5) s3_b17_l8_k272_860.1 s3_b17_l8_k272_866.2 (by decide)
private theorem s3_b17_l8_k272_868 : OddCensus 63802943797675961899382738893456539648 86552266578649897695004026990770781 ∧ GridScore 10000000 63802943797675961899382738893456539648 20258644 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_857.1 s3_b17_l8_k272_867.2 (by decide)
private theorem s3_b17_l8_k272_869 : OddCensus 69119855780815625390997967134577917952 97223683459054658845366344860449217 ∧ GridScore 10000000 69119855780815625390997967134577917952 20259817 :=
  checked_bundle (m:=120) (d:=75) (J:=3) (z:=5) s3_b17_l8_k272_852.1 s3_b17_l8_k272_868.2 (by decide)
private theorem s3_b17_l8_k272_870 : OddCensus 74436767763955288882613195375699296256 105164257231945646890454522044326423 ∧ GridScore 10000000 74436767763955288882613195375699296256 20260904 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_858.1 s3_b17_l8_k272_869.2 (by decide)
private theorem s3_b17_l8_k272_871 : OddCensus 79753679747094952374228423616820674560 111814592055062171042965608840727886 ∧ GridScore 10000000 79753679747094952374228423616820674560 20261906 :=
  checked_bundle (m:=120) (d:=75) (J:=3) (z:=5) s3_b17_l8_k272_854.1 s3_b17_l8_k272_870.2 (by decide)
private theorem s3_b17_l8_k272_872 : OddCensus 85070591730234615865843651857942052864 120393669025968369454210070115655596 ∧ GridScore 10000000 85070591730234615865843651857942052864 20262850 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_859.1 s3_b17_l8_k272_871.2 (by decide)
private theorem s3_b17_l8_k272_873 : OddCensus 95704415696513942849074108340184809472 127291215553510530027621400482766253 ∧ GridScore 10000000 95704415696513942849074108340184809472 20264513 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_861.1 s3_b17_l8_k272_872.2 (by decide)
private theorem s3_b17_l8_k272_874 : OddCensus 106338239662793269832304564822427566080 144893577897291952661645586818752257 ∧ GridScore 10000000 106338239662793269832304564822427566080 20266027 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_862.1 s3_b17_l8_k272_873.2 (by decide)
private theorem s3_b17_l8_k272_875 : OddCensus 116972063629072596815535021304670322688 154845942371642092321841588576092815 ∧ GridScore 10000000 116972063629072596815535021304670322688 20267351 :=
  checked_bundle (m:=123) (d:=77) (J:=3) (z:=5) s3_b17_l8_k272_860.1 s3_b17_l8_k272_874.2 (by decide)
private theorem s3_b17_l8_k272_876 : OddCensus 127605887595351923798765477786913079296 160990498235316550140650779302886597 ∧ GridScore 10000000 127605887595351923798765477786913079296 20268498 :=
  checked_bundle (m:=123) (d:=77) (J:=3) (z:=5) s3_b17_l8_k272_861.1 s3_b17_l8_k272_875.2 (by decide)
private theorem s3_b17_l8_k272_877 : OddCensus 138239711561631250781995934269155835904 183896732854167684453403211981838275 ∧ GridScore 10000000 138239711561631250781995934269155835904 20269607 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_865.1 s3_b17_l8_k272_876.2 (by decide)
private theorem s3_b17_l8_k272_878 : OddCensus 148873535527910577765226390751398592512 207260187669798794321639687004554459 ∧ GridScore 10000000 148873535527910577765226390751398592512 20270678 :=
  checked_bundle (m:=120) (d:=75) (J:=3) (z:=5) s3_b17_l8_k272_861.1 s3_b17_l8_k272_877.2 (by decide)
private theorem s3_b17_l8_k272_879 : OddCensus 159507359494189904748456847233641349120 213224710038943973735047134099527913 ∧ GridScore 10000000 159507359494189904748456847233641349120 20271633 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_867.1 s3_b17_l8_k272_878.2 (by decide)
private theorem s3_b17_l8_k272_880 : OddCensus 170141183460469231731687303715884105728 226178120173936174587467485429722841 ∧ GridScore 10000000 170141183460469231731687303715884105728 20272520 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_867.1 s3_b17_l8_k272_879.2 (by decide)
private theorem s3_b17_l8_k272_881 : OddCensus 191408831393027885698148216680369618944 252664605078961069074410560822788353 ∧ GridScore 10000000 191408831393027885698148216680369618944 20274171 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_869.1 s3_b17_l8_k272_880.2 (by decide)
private theorem s3_b17_l8_k272_882 : OddCensus 212676479325586539664609129644855132160 286139128307864654402562781805412448 ∧ GridScore 10000000 212676479325586539664609129644855132160 20275666 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_870.1 s3_b17_l8_k272_881.2 (by decide)
private theorem s3_b17_l8_k272_883 : OddCensus 233944127258145193631070042609340645376 301029798468101503683386125620071423 ∧ GridScore 10000000 233944127258145193631070042609340645376 20276953 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_873.1 s3_b17_l8_k272_882.2 (by decide)
private theorem s3_b17_l8_k272_884 : OddCensus 255211775190703847597530955573826158592 318632160811882926317410311956057427 ∧ GridScore 10000000 255211775190703847597530955573826158592 20278089 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_874.1 s3_b17_l8_k272_883.2 (by decide)
private theorem s3_b17_l8_k272_885 : OddCensus 276479423123262501563991868538311671808 360079727169398340949411065564631990 ∧ GridScore 10000000 276479423123262501563991868538311671808 20279175 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_873.1 s3_b17_l8_k272_884.2 (by decide)
private theorem s3_b17_l8_k272_886 : OddCensus 297747071055821155530452781502797185024 390363950784460234111844325843952666 ∧ GridScore 10000000 297747071055821155530452781502797185024 20280184 :=
  checked_bundle (m:=123) (d:=77) (J:=3) (z:=5) s3_b17_l8_k272_871.1 s3_b17_l8_k272_885.2 (by decide)
private theorem s3_b17_l8_k272_887 : OddCensus 319014718988379809496913694467282698240 413914145071486109370248615179991375 ∧ GridScore 10000000 319014718988379809496913694467282698240 20281111 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_875.1 s3_b17_l8_k272_886.2 (by decide)
private theorem s3_b17_l8_k272_888 : OddCensus 340282366920938463463374607431768211456 439448094527498706653312658978738264 ∧ GridScore 10000000 340282366920938463463374607431768211456 20281972 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_875.1 s3_b17_l8_k272_887.2 (by decide)
private theorem s3_b17_l8_k272_889 : OddCensus 382817662786055771396296433360739237888 479152808372569628344300047222621993 ∧ GridScore 10000000 382817662786055771396296433360739237888 20283537 :=
  checked_bundle (m:=123) (d:=77) (J:=3) (z:=5) s3_b17_l8_k272_874.1 s3_b17_l8_k272_888.2 (by decide)
private theorem s3_b17_l8_k272_890 : OddCensus 425352958651173079329218259289710264320 544815044592799380618271792380607507 ∧ GridScore 10000000 425352958651173079329218259289710264320 20284961 :=
  checked_bundle (m:=123) (d:=77) (J:=3) (z:=5) s3_b17_l8_k272_875.1 s3_b17_l8_k272_889.2 (by decide)
private theorem s3_b17_l8_k272_891 : OddCensus 467888254516290387262140085218681290752 600141770908143016385940011097398693 ∧ GridScore 10000000 467888254516290387262140085218681290752 20286244 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_881.1 s3_b17_l8_k272_890.2 (by decide)
private theorem s3_b17_l8_k272_892 : OddCensus 510423550381407695195061911147652317184 622997535874765177305356093353253751 ∧ GridScore 10000000 510423550381407695195061911147652317184 20287354 :=
  checked_bundle (m:=125) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_874.1 s3_b17_l8_k272_891.2 (by decide)
private theorem s3_b17_l8_k272_893 : OddCensus 552958846246525003127983737076623343616 706033959803688098909122857379610833 ∧ GridScore 10000000 552958846246525003127983737076623343616 20288419 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_881.1 s3_b17_l8_k272_892.2 (by decide)
private theorem s3_b17_l8_k272_894 : OddCensus 595494142111642311060905563005594370048 735376255754578937822797938463334348 ∧ GridScore 10000000 595494142111642311060905563005594370048 20289369 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_883.1 s3_b17_l8_k272_893.2 (by decide)
private theorem s3_b17_l8_k272_895 : OddCensus 638029437976759618993827388934565396480 783276837632732300725224919436172401 ∧ GridScore 10000000 638029437976759618993827388934565396480 20290246 :=
  checked_bundle (m:=123) (d:=77) (J:=3) (z:=5) s3_b17_l8_k272_880.1 s3_b17_l8_k272_894.2 (by decide)
private theorem s3_b17_l8_k272_896 : OddCensus 680564733841876926926749214863536422912 858026434272766140337461232818453327 ∧ GridScore 10000000 680564733841876926926749214863536422912 20291087 :=
  checked_bundle (m:=121) (d:=76) (J:=3) (z:=5) s3_b17_l8_k272_883.1 s3_b17_l8_k272_895.2 (by decide)
private theorem s3_b17_l8_k272_897 : OddCensus 765635325572111542792592866721478475776 911579699528233155079138501255868176 ∧ GridScore 10000000 765635325572111542792592866721478475776 20292576 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_886.1 s3_b17_l8_k272_896.2 (by decide)
private theorem s3_b17_l8_k272_898 : OddCensus 850705917302346158658436518579420528640 1047533134728567114448489196959306359 ∧ GridScore 10000000 850705917302346158658436518579420528640 20293945 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_888.1 s3_b17_l8_k272_897.2 (by decide)
private theorem s3_b17_l8_k272_899 : OddCensus 935776509032580774524280170437362581504 1107979006196410541316019260870779614 ∧ GridScore 10000000 935776509032580774524280170437362581504 20295130 :=
  checked_bundle (m:=126) (d:=79) (J:=3) (z:=5) s3_b17_l8_k272_885.1 s3_b17_l8_k272_898.2 (by decide)
private theorem s3_b17_l8_k272_900 : OddCensus 1020847100762815390390123822295304634368 1138263229811472434478452521150100290 ∧ GridScore 10000000 1020847100762815390390123822295304634368 20296144 :=
  checked_bundle (m:=126) (d:=79) (J:=3) (z:=5) s3_b17_l8_k272_886.1 s3_b17_l8_k272_899.2 (by decide)
private theorem s3_b17_l8_k272_901 : OddCensus 1105917692493050006255967474153246687232 1381965394023802397836881274215271958 ∧ GridScore 10000000 1105917692493050006255967474153246687232 20297186 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_891.1 s3_b17_l8_k272_900.2 (by decide)
private theorem s3_b17_l8_k272_902 : OddCensus 1190988284223284622121811126011188740096 1466343303304236217949526075182006661 ∧ GridScore 10000000 1190988284223284622121811126011188740096 20298134 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_891.1 s3_b17_l8_k272_901.2 (by decide)
private theorem s3_b17_l8_k272_903 : OddCensus 1276058875953519237987654777869130792960 1491690450447720045584179719039779601 ∧ GridScore 10000000 1276058875953519237987654777869130792960 20298969 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_892.1 s3_b17_l8_k272_902.2 (by decide)
private theorem s3_b17_l8_k272_904 : OddCensus 1361129467683753853853498429727072845824 1661596165833938454015828845634789268 ∧ GridScore 10000000 1361129467683753853853498429727072845824 20299783 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_893.1 s3_b17_l8_k272_903.2 (by decide)
private theorem s3_b17_l8_k272_905 : OddCensus 1531270651144223085585185733442956951552 1777807753242124779757386289287165368 ∧ GridScore 10000000 1531270651144223085585185733442956951552 20301235 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_894.1 s3_b17_l8_k272_904.2 (by decide)
private theorem s3_b17_l8_k272_906 : OddCensus 1701411834604692317316873037158841057280 2071705132498041289212576747177671635 ∧ GridScore 10000000 1701411834604692317316873037158841057280 20302588 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_896.1 s3_b17_l8_k272_905.2 (by decide)
private theorem s3_b17_l8_k272_907 : OddCensus 1871553018065161549048560340874725163008 2201832517857712499642339247991906081 ∧ GridScore 10000000 1871553018065161549048560340874725163008 20303765 :=
  checked_bundle (m:=126) (d:=79) (J:=3) (z:=5) s3_b17_l8_k272_893.1 s3_b17_l8_k272_906.2 (by decide)
private theorem s3_b17_l8_k272_908 : OddCensus 2041694201525630780780247644590609268736 2231174813808603338556014329075629596 ∧ GridScore 10000000 2041694201525630780780247644590609268736 20304759 :=
  checked_bundle (m:=126) (d:=79) (J:=3) (z:=5) s3_b17_l8_k272_894.1 s3_b17_l8_k272_907.2 (by decide)
private theorem s3_b17_l8_k272_909 : OddCensus 2211835384986100012511934948306493374464 2669134870250867637502664225504608262 ∧ GridScore 10000000 2211835384986100012511934948306493374464 20305765 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_899.1 s3_b17_l8_k272_908.2 (by decide)
private theorem s3_b17_l8_k272_910 : OddCensus 2381976568446569244243622252022377480192 2758495543885024791045784149675178729 ∧ GridScore 10000000 2381976568446569244243622252022377480192 20306656 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_899.1 s3_b17_l8_k272_909.2 (by decide)
private theorem s3_b17_l8_k272_911 : OddCensus 2552117751907038475975309555738261585920 2875649058957382171036099772523151990 ∧ GridScore 10000000 2552117751907038475975309555738261585920 20307461 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_900.1 s3_b17_l8_k272_910.2 (by decide)
private theorem s3_b17_l8_k272_912 : OddCensus 2722258935367507707706996859454145691648 3214118857693306313381517257579618415 ∧ GridScore 10000000 2722258935367507707706996859454145691648 20308249 :=
  checked_bundle (m:=127) (d:=80) (J:=3) (z:=5) s3_b17_l8_k272_902.1 s3_b17_l8_k272_911.2 (by decide)
private theorem s3_b17_l8_k272_913 : OddCensus 3062541302288446171170371466885913903104 3351676843277447142415843846789222486 ∧ GridScore 10000000 3062541302288446171170371466885913903104 20309618 :=
  checked_bundle (m:=126) (d:=79) (J:=3) (z:=5) s3_b17_l8_k272_899.1 s3_b17_l8_k272_912.2 (by decide)
private theorem s3_b17_l8_k272_914 : OddCensus 3402823669209384634633746074317682114560 3755910706406015135761581204721616974 ∧ GridScore 10000000 3402823669209384634633746074317682114560 20310845 :=
  checked_bundle (m:=126) (d:=79) (J:=3) (z:=5) s3_b17_l8_k272_900.1 s3_b17_l8_k272_913.2 (by decide)
private theorem s3_b17_l8_k272_915 : OddCensus 3743106036130323098097120681749450326016 4259796042556224100288044521621522603 ∧ GridScore 10000000 3743106036130323098097120681749450326016 20311984 :=
  checked_bundle (m:=128) (d:=80) (J:=3) (z:=5) s3_b17_l8_k272_898.1 s3_b17_l8_k272_914.2 (by decide)
private theorem s3_b17_l8_k272_916 : OddCensus 4083388403051261561560495289181218537472 4320241914024067527155574585532995858 ∧ GridScore 10000000 4083388403051261561560495289181218537472 20312946 :=
  checked_bundle (m:=128) (d:=80) (J:=3) (z:=5) s3_b17_l8_k272_899.1 s3_b17_l8_k272_915.2 (by decide)
private theorem s3_b17_l8_k272_917 : OddCensus 4423670769972200025023869896612986748928 5027142921455493355665565724512453576 ∧ GridScore 10000000 4423670769972200025023869896612986748928 20313894 :=
  checked_bundle (m:=126) (d:=79) (J:=3) (z:=5) s3_b17_l8_k272_904.1 s3_b17_l8_k272_916.2 (by decide)
private theorem s3_b17_l8_k272_918 : OddCensus 4763953136893138488487244504044754960384 5500374211058079332386631463998786429 ∧ GridScore 10000000 4763953136893138488487244504044754960384 20314783 :=
  checked_bundle (m:=124) (d:=78) (J:=3) (z:=5) s3_b17_l8_k272_907.1 s3_b17_l8_k272_917.2 (by decide)
private theorem s3_b17_l8_k272_919 : OddCensus 5104235503814076951950619111476523171840 5517304148377185781590427265817903488 ∧ GridScore 10000000 5104235503814076951950619111476523171840 20315556 :=
  checked_bundle (m:=126) (d:=79) (J:=3) (z:=5) s3_b17_l8_k272_905.1 s3_b17_l8_k272_918.2 (by decide)
private theorem s3_b17_l8_k272_920 : OddCensus 5444517870735015415413993718908291383296 6185151167146608391228921821361483567 ∧ GridScore 10000000 5444517870735015415413993718908291383296 20316314 :=
  checked_bundle (m:=126) (d:=79) (J:=3) (z:=5) s3_b17_l8_k272_906.1 s3_b17_l8_k272_919.2 (by decide)
private theorem s3_b17_l8_k272_921 : OddCensus 6125082604576892342340742933771827806208 6689228192019785701841988419828791825 ∧ GridScore 10000000 6125082604576892342340742933771827806208 20317680 :=
  checked_bundle (m:=126) (d:=79) (J:=3) (z:=5) s3_b17_l8_k272_907.1 s3_b17_l8_k272_920.2 (by decide)
private theorem s3_b17_l8_k272_922 : OddCensus 6805647338418769269267492148635364229120 7429819803518610698423823272383649912 ∧ GridScore 10000000 6805647338418769269267492148635364229120 20318894 :=
  checked_bundle (m:=127) (d:=80) (J:=3) (z:=5) s3_b17_l8_k272_913.1 s3_b17_l8_k272_921.2 (by decide)
private theorem s3_b17_l8_k272_923 : OddCensus 7486212072260646196194241363498900652032 7895888080383194757224830033930124334 ∧ GridScore 10000000 7486212072260646196194241363498900652032 20319949 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_911.1 s3_b17_l8_k272_922.2 (by decide)
private theorem s3_b17_l8_k272_924 : OddCensus 8166776806102523123120990578362437074944 8234357879119118899570247518986590759 ∧ GridScore 10000000 8166776806102523123120990578362437074944 20320866 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_912.1 s3_b17_l8_k272_923.2 (by decide)
private theorem s3_b17_l8_k272_925 : OddCensus 8847341539944400050047739793225973497856 9563568577191277813451548132725831120 ∧ GridScore 10000000 8847341539944400050047739793225973497856 20321767 :=
  checked_bundle (m:=127) (d:=80) (J:=3) (z:=5) s3_b17_l8_k272_916.1 s3_b17_l8_k272_924.2 (by decide)
private theorem s3_b17_l8_k272_926 : OddCensus 9527906273786276976974489008089509920768 10456719994034063045898621702197624914 ∧ GridScore 10000000 9527906273786276976974489008089509920768 20322612 :=
  checked_bundle (m:=126) (d:=79) (J:=3) (z:=5) s3_b17_l8_k272_913.1 s3_b17_l8_k272_925.2 (by decide)
private theorem s3_b17_l8_k272_927 : OddCensus 10208471007628153903901238222953046343680 10830669633547569146081925799850698726 ∧ GridScore 10000000 10208471007628153903901238222953046343680 20323370 :=
  checked_bundle (m:=126) (d:=79) (J:=3) (z:=5) s3_b17_l8_k272_913.1 s3_b17_l8_k272_926.2 (by decide)
private theorem s3_b17_l8_k272_928 : OddCensus 10889035741470030830827987437816582766592 11790154574694942979571139913731981119 ∧ GridScore 10000000 10889035741470030830827987437816582766592 20324092 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_915.1 s3_b17_l8_k272_927.2 (by decide)
private theorem s3_b17_l8_k272_929 : OddCensus 12250165209153784684681485867543655612416 12850907581176277270900183231566267147 ∧ GridScore 10000000 12250165209153784684681485867543655612416 20325404 :=
  checked_bundle (m:=128) (d:=80) (J:=3) (z:=5) s3_b17_l8_k272_912.1 s3_b17_l8_k272_928.2 (by decide)
private theorem s3_b17_l8_k272_930 : OddCensus 13611294676837538538534984297270728458240 14416882180888732232104785222165988782 ∧ GridScore 10000000 13611294676837538538534984297270728458240 20326581 :=
  checked_bundle (m:=126) (d:=79) (J:=3) (z:=5) s3_b17_l8_k272_916.1 s3_b17_l8_k272_929.2 (by decide)
private theorem s3_b17_l8_k272_931 : OddCensus 14972424144521292392388482726997801304064 15557782191228810953967887788631848176 ∧ GridScore 10000000 14972424144521292392388482726997801304064 20327621 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_919.1 s3_b17_l8_k272_930.2 (by decide)
private theorem s3_b17_l8_k272_932 : OddCensus 16333553612205046246241981156724874149888 16049013001991423091851160879744384239 ∧ GridScore 10000000 16333553612205046246241981156724874149888 20328515 :=
  checked_bundle (m:=130) (d:=82) (J:=3) (z:=5) s3_b17_l8_k272_924.1 s3_b17_l8_k272_931.2 (by decide)
private theorem s3_b17_l8_k272_933 : OddCensus 17694683079888800100095479586451946995712 18704361454819575829408839973225675385 ∧ GridScore 10000000 17694683079888800100095479586451946995712 20329396 :=
  checked_bundle (m:=127) (d:=80) (J:=3) (z:=5) s3_b17_l8_k272_924.1 s3_b17_l8_k272_932.2 (by decide)
private theorem s3_b17_l8_k272_934 : OddCensus 19055812547572553953948978016179019841536 19980417357083142163895648925901080772 ∧ GridScore 10000000 19055812547572553953948978016179019841536 20330203 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_922.1 s3_b17_l8_k272_933.2 (by decide)
private theorem s3_b17_l8_k272_935 : OddCensus 20416942015256307807802476445906092687360 21561688750196364261584408087309867649 ∧ GridScore 10000000 20416942015256307807802476445906092687360 20330958 :=
  checked_bundle (m:=128) (d:=80) (J:=3) (z:=5) s3_b17_l8_k272_918.1 s3_b17_l8_k272_934.2 (by decide)
private theorem s3_b17_l8_k272_936 : OddCensus 21778071482940061661655974875633165533184 22883840679815185550360459366050661741 ∧ GridScore 10000000 21778071482940061661655974875633165533184 20331659 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_923.1 s3_b17_l8_k272_935.2 (by decide)
private theorem s3_b17_l8_k272_937 : OddCensus 24500330418307569369362971735087311224832 23295074943396556658136438303207507791 ∧ GridScore 10000000 24500330418307569369362971735087311224832 20332848 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_924.1 s3_b17_l8_k272_936.2 (by decide)
private theorem s3_b17_l8_k272_938 : OddCensus 27222589353675077077069968594541456916480 28027556569024407097559177617122028118 ∧ GridScore 10000000 27222589353675077077069968594541456916480 20333992 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_926.1 s3_b17_l8_k272_937.2 (by decide)
private theorem s3_b17_l8_k272_939 : OddCensus 29944848289042584784776965453995602608128 29477536195796914546915257045818510866 ∧ GridScore 10000000 29944848289042584784776965453995602608128 20334977 :=
  checked_bundle (m:=131) (d:=82) (J:=3) (z:=5) s3_b17_l8_k272_923.1 s3_b17_l8_k272_938.2 (by decide)
private theorem s3_b17_l8_k272_940 : OddCensus 32667107224410092492483962313449748299776 29816005994532838689260674530874977291 ∧ GridScore 10000000 32667107224410092492483962313449748299776 20335807 :=
  checked_bundle (m:=131) (d:=82) (J:=3) (z:=5) s3_b17_l8_k272_924.1 s3_b17_l8_k272_939.2 (by decide)
private theorem s3_b17_l8_k272_941 : OddCensus 35389366159777600200190959172903893991424 35441983177592433908749469407897642695 ∧ GridScore 10000000 35389366159777600200190959172903893991424 20336642 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_929.1 s3_b17_l8_k272_940.2 (by decide)
private theorem s3_b17_l8_k272_942 : OddCensus 38111625095145107907897956032358039683072 39445312823172348197617875077100470877 ∧ GridScore 10000000 38111625095145107907897956032358039683072 20337439 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_930.1 s3_b17_l8_k272_941.2 (by decide)
private theorem s3_b17_l8_k272_943 : OddCensus 40833884030512615615604952891812185374720 39518077288017795163048436529200850502 ∧ GridScore 10000000 40833884030512615615604952891812185374720 20338131 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_930.1 s3_b17_l8_k272_942.2 (by decide)
private theorem s3_b17_l8_k272_944 : OddCensus 43556142965880123323311949751266331066368 43169096809070780178005904226370196068 ∧ GridScore 10000000 43556142965880123323311949751266331066368 20338792 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_931.1 s3_b17_l8_k272_943.2 (by decide)
private theorem s3_b17_l8_k272_945 : OddCensus 49000660836615138738725943470174622449664 46170447130546298608983542448186218303 ∧ GridScore 10000000 49000660836615138738725943470174622449664 20339970 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_932.1 s3_b17_l8_k272_944.2 (by decide)
private theorem s3_b17_l8_k272_946 : OddCensus 54445178707350154154139937189082913832960 54738385171765854733158924946217933465 ∧ GridScore 10000000 54445178707350154154139937189082913832960 20341088 :=
  checked_bundle (m:=127) (d:=80) (J:=3) (z:=5) s3_b17_l8_k272_937.1 s3_b17_l8_k272_945.2 (by decide)
private theorem s3_b17_l8_k272_947 : OddCensus 59889696578085169569553930907991205216256 56993391687409633436974150921777076691 ∧ GridScore 10000000 59889696578085169569553930907991205216256 20342040 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_937.1 s3_b17_l8_k272_946.2 (by decide)
private theorem s3_b17_l8_k272_948 : OddCensus 65334214448820184984967924626899496599552 56993391687409633436974150921777076691 ∧ GridScore 10000000 65334214448820184984967924626899496599552 20342834 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_937.1 s3_b17_l8_k272_947.2 (by decide)
private theorem s3_b17_l8_k272_949 : OddCensus 70778732319555200400381918345807787982848 68404461671383422968404449203769879262 ∧ GridScore 10000000 70778732319555200400381918345807787982848 20343640 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_937.1 s3_b17_l8_k272_948.2 (by decide)
private theorem s3_b17_l8_k272_950 : OddCensus 76223250190290215815795912064716079366144 73934537645617441638121716455622047102 ∧ GridScore 10000000 76223250190290215815795912064716079366144 20344387 :=
  checked_bundle (m:=131) (d:=82) (J:=3) (z:=5) s3_b17_l8_k272_934.1 s3_b17_l8_k272_949.2 (by decide)
private theorem s3_b17_l8_k272_951 : OddCensus 81667768061025231231209905783624370749440 78229946783282532959446480231191751558 ∧ GridScore 10000000 81667768061025231231209905783624370749440 20345072 :=
  checked_bundle (m:=129) (d:=81) (J:=3) (z:=5) s3_b17_l8_k272_938.1 s3_b17_l8_k272_950.2 (by decide)
private theorem s3_b17_l8_k272_952 : OddCensus 87112285931760246646623899502532662132736 80363481110552453857517243458729330641 ∧ GridScore 10000000 87112285931760246646623899502532662132736 20345688 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_940.1 s3_b17_l8_k272_951.2 (by decide)
private theorem s3_b17_l8_k272_953 : OddCensus 98001321673230277477451886940349244899328 88040019289637716027207719338872667387 ∧ GridScore 10000000 98001321673230277477451886940349244899328 20346811 :=
  checked_bundle (m:=131) (d:=82) (J:=3) (z:=5) s3_b17_l8_k272_937.1 s3_b17_l8_k272_952.2 (by decide)
private theorem s3_b17_l8_k272_954 : OddCensus 108890357414700308308279874378165827665920 103563324972972426361475672158731380980 ∧ GridScore 10000000 108890357414700308308279874378165827665920 20347868 :=
  checked_bundle (m:=131) (d:=82) (J:=3) (z:=5) s3_b17_l8_k272_938.1 s3_b17_l8_k272_953.2 (by decide)
private theorem s3_b17_l8_k272_955 : OddCensus 119779393156170339139107861815982410432512 113567080618572452166658967685325356103 ∧ GridScore 10000000 119779393156170339139107861815982410432512 20348817 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_945.1 s3_b17_l8_k272_954.2 (by decide)
private theorem s3_b17_l8_k272_956 : OddCensus 130668428897640369969935849253798993199104 113567080618572452166658967685325356103 ∧ GridScore 10000000 130668428897640369969935849253798993199104 20349608 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_945.1 s3_b17_l8_k272_955.2 (by decide)
private theorem s3_b17_l8_k272_957 : OddCensus 141557464639110400800763836691615575965696 132559399696954172962356390961395382089 ∧ GridScore 10000000 141557464639110400800763836691615575965696 20350389 :=
  checked_bundle (m:=131) (d:=82) (J:=3) (z:=5) s3_b17_l8_k272_941.1 s3_b17_l8_k272_956.2 (by decide)
private theorem s3_b17_l8_k272_958 : OddCensus 152446500380580431631591824129432158732288 141239183547442325384068432468200998941 ∧ GridScore 10000000 152446500380580431631591824129432158732288 20351102 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_947.1 s3_b17_l8_k272_957.2 (by decide)
private theorem s3_b17_l8_k272_959 : OddCensus 163335536122050462462419811567248741498880 147426317865086394111500571588642783162 ∧ GridScore 10000000 163335536122050462462419811567248741498880 20351747 :=
  checked_bundle (m:=131) (d:=82) (J:=3) (z:=5) s3_b17_l8_k272_943.1 s3_b17_l8_k272_958.2 (by decide)
private theorem s3_b17_l8_k272_960 : OddCensus 174224571863520493293247799005065324265472 157601664921913875434967955380366674666 ∧ GridScore 10000000 174224571863520493293247799005065324265472 20352351 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_948.1 s3_b17_l8_k272_959.2 (by decide)
private theorem s3_b17_l8_k272_961 : OddCensus 196002643346460554954903773880698489798656 175029487877656671974634854311330753802 ∧ GridScore 10000000 196002643346460554954903773880698489798656 20353468 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_950.1 s3_b17_l8_k272_960.2 (by decide)
private theorem s3_b17_l8_k272_962 : OddCensus 217780714829400616616559748756331655331840 196174055387328301685378474396185242708 ∧ GridScore 10000000 217780714829400616616559748756331655331840 20354469 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_951.1 s3_b17_l8_k272_961.2 (by decide)
private theorem s3_b17_l8_k272_963 : OddCensus 239558786312340678278215723631964820865024 213397108635792516254530168831370831782 ∧ GridScore 10000000 239558786312340678278215723631964820865024 20355360 :=
  checked_bundle (m:=134) (d:=84) (J:=3) (z:=5) s3_b17_l8_k272_949.1 s3_b17_l8_k272_962.2 (by decide)
private theorem s3_b17_l8_k272_964 : OddCensus 261336857795280739939871698507597986398208 218927184610026534924247436083222999622 ∧ GridScore 10000000 261336857795280739939871698507597986398208 20356122 :=
  checked_bundle (m:=134) (d:=84) (J:=3) (z:=5) s3_b17_l8_k272_950.1 s3_b17_l8_k272_963.2 (by decide)
private theorem s3_b17_l8_k272_965 : OddCensus 283114929278220801601527673383231151931392 255205750321031271866245378942294441030 ∧ GridScore 10000000 283114929278220801601527673383231151931392 20356874 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_954.1 s3_b17_l8_k272_964.2 (by decide)
private theorem s3_b17_l8_k272_966 : OddCensus 304893000761160863263183648258864317464576 278960194742047779640180773068561719156 ∧ GridScore 10000000 304893000761160863263183648258864317464576 20357578 :=
  checked_bundle (m:=131) (d:=82) (J:=3) (z:=5) s3_b17_l8_k272_950.1 s3_b17_l8_k272_965.2 (by decide)
private theorem s3_b17_l8_k272_967 : OddCensus 326671072244100924924839623134497482997760 282058664338637836060847530778173200603 ∧ GridScore 10000000 326671072244100924924839623134497482997760 20358195 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_955.1 s3_b17_l8_k272_966.2 (by decide)
private theorem s3_b17_l8_k272_968 : OddCensus 348449143727040986586495598010130648530944 298907822710644374450266387087457985053 ∧ GridScore 10000000 348449143727040986586495598010130648530944 20358767 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_956.1 s3_b17_l8_k272_967.2 (by decide)
private theorem s3_b17_l8_k272_969 : OddCensus 392005286692921109909807547761396979597312 343429084011520786057094708179618412341 ∧ GridScore 10000000 392005286692921109909807547761396979597312 20359863 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_958.1 s3_b17_l8_k272_968.2 (by decide)
private theorem s3_b17_l8_k272_970 : OddCensus 435561429658801233233119497512663310663680 382827858075642943224845226521510656737 ∧ GridScore 10000000 435561429658801233233119497512663310663680 20360840 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_959.1 s3_b17_l8_k272_969.2 (by decide)
private theorem s3_b17_l8_k272_971 : OddCensus 479117572624681356556431447263929641730048 422376080651506037009401792037977439860 ∧ GridScore 10000000 479117572624681356556431447263929641730048 20361722 :=
  checked_bundle (m:=135) (d:=85) (J:=3) (z:=5) s3_b17_l8_k272_962.1 s3_b17_l8_k272_970.2 (by decide)
private theorem s3_b17_l8_k272_972 : OddCensus 522673715590561479879743397015195972796416 422376080651506037009401792037977439860 ∧ GridScore 10000000 522673715590561479879743397015195972796416 20362457 :=
  checked_bundle (m:=135) (d:=85) (J:=3) (z:=5) s3_b17_l8_k272_962.1 s3_b17_l8_k272_971.2 (by decide)
private theorem s3_b17_l8_k272_973 : OddCensus 566229858556441603203055346766462303862784 498972229085911004356398554566192254083 ∧ GridScore 10000000 566229858556441603203055346766462303862784 20363192 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_962.1 s3_b17_l8_k272_972.2 (by decide)
private theorem s3_b17_l8_k272_974 : OddCensus 609786001522321726526367296517728634929152 520083282332936608650282254449369055966 ∧ GridScore 10000000 609786001522321726526367296517728634929152 20363849 :=
  checked_bundle (m:=134) (d:=84) (J:=3) (z:=5) s3_b17_l8_k272_960.1 s3_b17_l8_k272_973.2 (by decide)
private theorem s3_b17_l8_k272_975 : OddCensus 653342144488201849849679246268994965995520 550380276075923284042907295017066520782 ∧ GridScore 10000000 653342144488201849849679246268994965995520 20364451 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_963.1 s3_b17_l8_k272_974.2 (by decide)
private theorem s3_b17_l8_k272_976 : OddCensus 696898287454081973172991196020261297061888 589121991796635391152942941490369148797 ∧ GridScore 10000000 696898287454081973172991196020261297061888 20365015 :=
  checked_bundle (m:=132) (d:=83) (J:=3) (z:=5) s3_b17_l8_k272_964.1 s3_b17_l8_k272_975.2 (by decide)
private theorem s3_b17_l8_k272_977 : OddCensus 784010573385842219819615095522793959194624 631151996280555581543755633278988100268 ∧ GridScore 10000000 784010573385842219819615095522793959194624 20366022 :=
  checked_bundle (m:=134) (d:=84) (J:=3) (z:=5) s3_b17_l8_k272_962.1 s3_b17_l8_k272_976.2 (by decide)
private theorem s3_b17_l8_k272_978 : OddCensus 871122859317602466466238995025326621327360 720871373011224342755970187527974165602 ∧ GridScore 10000000 871122859317602466466238995025326621327360 20366942 :=
  checked_bundle (m:=134) (d:=84) (J:=3) (z:=5) s3_b17_l8_k272_963.1 s3_b17_l8_k272_977.2 (by decide)
private theorem s3_b17_l8_k272_979 : OddCensus 958235145249362713112862894527859283460096 818712914518352231882039193498121154718 ∧ GridScore 10000000 958235145249362713112862894527859283460096 20367797 :=
  checked_bundle (m:=136) (d:=85) (J:=3) (z:=5) s3_b17_l8_k272_962.1 s3_b17_l8_k272_978.2 (by decide)
private theorem s3_b17_l8_k272_980 : OddCensus 1045347431181122959759486794030391945592832 818712914518352231882039193498121154718 ∧ GridScore 10000000 1045347431181122959759486794030391945592832 20368509 :=
  checked_bundle (m:=136) (d:=85) (J:=3) (z:=5) s3_b17_l8_k272_962.1 s3_b17_l8_k272_979.2 (by decide)
private theorem s3_b17_l8_k272_981 : OddCensus 1132459717112883206406110693532924607725568 934525575678478755848413269102377486943 ∧ GridScore 10000000 1132459717112883206406110693532924607725568 20369197 :=
  checked_bundle (m:=134) (d:=84) (J:=3) (z:=5) s3_b17_l8_k272_967.1 s3_b17_l8_k272_980.2 (by decide)
private theorem s3_b17_l8_k272_982 : OddCensus 1219572003044643453052734593035457269858304 987881143811950375319460086142457932740 ∧ GridScore 10000000 1219572003044643453052734593035457269858304 20369821 :=
  checked_bundle (m:=135) (d:=85) (J:=3) (z:=5) s3_b17_l8_k272_972.1 s3_b17_l8_k272_981.2 (by decide)
private theorem s3_b17_l8_k272_983 : OddCensus 1306684288976403699699358492537989931991040 1068392318833566252487723306317623174941 ∧ GridScore 10000000 1306684288976403699699358492537989931991040 20370406 :=
  checked_bundle (m:=134) (d:=84) (J:=3) (z:=5) s3_b17_l8_k272_969.1 s3_b17_l8_k272_982.2 (by decide)
private theorem s3_b17_l8_k272_984 : OddCensus 1393796574908163946345982392040522594123776 1140888642315770799130786166131423651201 ∧ GridScore 10000000 1393796574908163946345982392040522594123776 20370952 :=
  checked_bundle (m:=134) (d:=84) (J:=3) (z:=5) s3_b17_l8_k272_969.1 s3_b17_l8_k272_983.2 (by decide)
private theorem s3_b17_l8_k272_985 : OddCensus 1568021146771684439639230191045587918389248 1228986351868456490014977247942443112238 ∧ GridScore 10000000 1568021146771684439639230191045587918389248 20371932 :=
  checked_bundle (m:=135) (d:=85) (J:=3) (z:=5) s3_b17_l8_k272_975.1 s3_b17_l8_k272_984.2 (by decide)
private theorem s3_b17_l8_k272_986 : OddCensus 1742245718635204932932477990050653242654720 1422859084705177655177837245025260790300 ∧ GridScore 10000000 1742245718635204932932477990050653242654720 20372840 :=
  checked_bundle (m:=135) (d:=85) (J:=3) (z:=5) s3_b17_l8_k272_977.1 s3_b17_l8_k272_985.2 (by decide)
private theorem s3_b17_l8_k272_987 : OddCensus 1916470290498725426225725789055718566920192 1494170683590780089799245367739773750586 ∧ GridScore 10000000 1916470290498725426225725789055718566920192 20373620 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_974.1 s3_b17_l8_k272_986.2 (by decide)
private theorem s3_b17_l8_k272_988 : OddCensus 2090694862362245919518973588060783891185664 1524467677333766765191870408307471215402 ∧ GridScore 10000000 2090694862362245919518973588060783891185664 20374283 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_975.1 s3_b17_l8_k272_987.2 (by decide)
private theorem s3_b17_l8_k272_989 : OddCensus 2264919434225766412812221387065849215451136 1836622028207152040840144122886186041902 ∧ GridScore 10000000 2264919434225766412812221387065849215451136 20374959 :=
  checked_bundle (m:=135) (d:=85) (J:=3) (z:=5) s3_b17_l8_k272_979.1 s3_b17_l8_k272_988.2 (by decide)
private theorem s3_b17_l8_k272_990 : OddCensus 2439144006089286906105469186070914539716608 1946467446078735124752001798931288153678 ∧ GridScore 10000000 2439144006089286906105469186070914539716608 20375573 :=
  checked_bundle (m:=135) (d:=85) (J:=3) (z:=5) s3_b17_l8_k272_980.1 s3_b17_l8_k272_989.2 (by decide)
private theorem s3_b17_l8_k272_991 : OddCensus 2613368577952807399398716985075979863982080 2065535701999367432468529857311338472703 ∧ GridScore 10000000 2613368577952807399398716985075979863982080 20376138 :=
  checked_bundle (m:=135) (d:=85) (J:=3) (z:=5) s3_b17_l8_k272_981.1 s3_b17_l8_k272_990.2 (by decide)
private theorem s3_b17_l8_k272_992 : OddCensus 2787593149816327892691964784081045188247552 2182002474897989564479414857463581207532 ∧ GridScore 10000000 2787593149816327892691964784081045188247552 20376660 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_978.1 s3_b17_l8_k272_991.2 (by decide)
private theorem s3_b17_l8_k272_993 : OddCensus 3136042293543368879278460382091175836778496 2417996853468995074632889452322874256812 ∧ GridScore 10000000 3136042293543368879278460382091175836778496 20377624 :=
  checked_bundle (m:=136) (d:=85) (J:=3) (z:=5) s3_b17_l8_k272_975.1 s3_b17_l8_k272_992.2 (by decide)
private theorem s3_b17_l8_k272_994 : OddCensus 3484491437270409865864955980101306485309440 2776113648537874991244736408470734013738 ∧ GridScore 10000000 3484491437270409865864955980101306485309440 20378510 :=
  checked_bundle (m:=134) (d:=84) (J:=3) (z:=5) s3_b17_l8_k272_979.1 s3_b17_l8_k272_993.2 (by decide)
private theorem s3_b17_l8_k272_995 : OddCensus 3832940580997450852451451578111437133840384 2936055946327637337617386312723267321980 ∧ GridScore 10000000 3832940580997450852451451578111437133840384 20379277 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_982.1 s3_b17_l8_k272_994.2 (by decide)
private theorem s3_b17_l8_k272_996 : OddCensus 4181389724724491839037947176121567782371328 3016567121349253214785649532898432564181 ∧ GridScore 10000000 4181389724724491839037947176121567782371328 20379933 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_983.1 s3_b17_l8_k272_995.2 (by decide)
private theorem s3_b17_l8_k272_997 : OddCensus 4529838868451532825624442774131698430902272 3526733316207873923965301243740109538154 ∧ GridScore 10000000 4529838868451532825624442774131698430902272 20380582 :=
  checked_bundle (m:=135) (d:=85) (J:=3) (z:=5) s3_b17_l8_k272_987.1 s3_b17_l8_k272_996.2 (by decide)
private theorem s3_b17_l8_k272_998 : OddCensus 4878288012178573812210938372141829079433216 3664204855013065192887385031168454848788 ∧ GridScore 10000000 4878288012178573812210938372141829079433216 20381160 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_985.1 s3_b17_l8_k272_997.2 (by decide)
private theorem s3_b17_l8_k272_999 : OddCensus 5226737155905614798797433970151959727964160 4047219871333598406831716864612057046993 ∧ GridScore 10000000 5226737155905614798797433970151959727964160 20381714 :=
  checked_bundle (m:=136) (d:=85) (J:=3) (z:=5) s3_b17_l8_k272_981.1 s3_b17_l8_k272_998.2 (by decide)
private theorem s3_b17_l8_k272_1000 : OddCensus 5575186299632655785383929568162090376495104 4330914192598599466375914761709131631675 ∧ GridScore 10000000 5575186299632655785383929568162090376495104 20382232 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_986.1 s3_b17_l8_k272_999.2 (by decide)
private theorem s3_b17_l8_k272_1001 : OddCensus 6272084587086737758556920764182351673556992 4446729881107297208638759748178685299262 ∧ GridScore 10000000 6272084587086737758556920764182351673556992 20383119 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_988.1 s3_b17_l8_k272_1000.2 (by decide)
private theorem s3_b17_l8_k272_1002 : OddCensus 6968982874540819731729911960202612970618880 5245927932609604224861515019402602473072 ∧ GridScore 10000000 6968982874540819731729911960202612970618880 20383956 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_989.1 s3_b17_l8_k272_1001.2 (by decide)
private theorem s3_b17_l8_k272_1003 : OddCensus 7665881161994901704902903156222874267680768 5680081673150695331937630199853581273156 ∧ GridScore 10000000 7665881161994901704902903156222874267680768 20384697 :=
  checked_bundle (m:=139) (d:=87) (J:=3) (z:=5) s3_b17_l8_k272_987.1 s3_b17_l8_k272_1002.2 (by decide)
private theorem s3_b17_l8_k272_1004 : OddCensus 8362779449448983678075894352243135564742656 5710378666893682007330255240421278737972 ∧ GridScore 10000000 8362779449448983678075894352243135564742656 20385318 :=
  checked_bundle (m:=139) (d:=87) (J:=3) (z:=5) s3_b17_l8_k272_988.1 s3_b17_l8_k272_1003.2 (by decide)
private theorem s3_b17_l8_k272_1005 : OddCensus 9059677736903065651248885548263396861804544 6801390159129290739803223462129695382602 ∧ GridScore 10000000 9059677736903065651248885548263396861804544 20385944 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_993.1 s3_b17_l8_k272_1004.2 (by decide)
private theorem s3_b17_l8_k272_1006 : OddCensus 9756576024357147624421876744283658158866432 7274226763878103848128893195587554487427 ∧ GridScore 10000000 9756576024357147624421876744283658158866432 20386518 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_993.1 s3_b17_l8_k272_1005.2 (by decide)
private theorem s3_b17_l8_k272_1007 : OddCensus 10453474311811229597594867940303919455928320 7646550654827092396989551974922757486838 ∧ GridScore 10000000 10453474311811229597594867940303919455928320 20387041 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_994.1 s3_b17_l8_k272_1006.2 (by decide)
private theorem s3_b17_l8_k272_1008 : OddCensus 11150372599265311570767859136324180752990208 8133594355456014137564033531567959834148 ∧ GridScore 10000000 11150372599265311570767859136324180752990208 20387528 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_994.1 s3_b17_l8_k272_1007.2 (by decide)
private theorem s3_b17_l8_k272_1009 : OddCensus 12544169174173475517113841528364703347113984 8861091528896314101679428212640860731901 ∧ GridScore 10000000 12544169174173475517113841528364703347113984 20388411 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_996.1 s3_b17_l8_k272_1008.2 (by decide)
private theorem s3_b17_l8_k272_1010 : OddCensus 13937965749081639463459823920405225941237760 10208198709493181391267351567414917482130 ∧ GridScore 10000000 13937965749081639463459823920405225941237760 20389225 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_998.1 s3_b17_l8_k272_1009.2 (by decide)
private theorem s3_b17_l8_k272_1011 : OddCensus 15331762323989803409805806312445748535361536 10874908047078715664755881297955594265017 ∧ GridScore 10000000 15331762323989803409805806312445748535361536 20389935 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1000.1 s3_b17_l8_k272_1010.2 (by decide)
private theorem s3_b17_l8_k272_1012 : OddCensus 16725558898897967356151788704486271129485312 10990723735587413407018726284425147932604 ∧ GridScore 10000000 16725558898897967356151788704486271129485312 20390533 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1001.1 s3_b17_l8_k272_1011.2 (by decide)
private theorem s3_b17_l8_k272_1013 : OddCensus 18119355473806131302497771096526793723609088 13199309396547779906730615944604984308357 ∧ GridScore 10000000 18119355473806131302497771096526793723609088 20391141 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_1001.1 s3_b17_l8_k272_1012.2 (by decide)
private theorem s3_b17_l8_k272_1014 : OddCensus 19513152048714295248843753488567316317732864 13700560193056810279553909324437529898152 ∧ GridScore 10000000 19513152048714295248843753488567316317732864 20391682 :=
  checked_bundle (m:=137) (d:=86) (J:=3) (z:=5) s3_b17_l8_k272_1001.1 s3_b17_l8_k272_1013.2 (by decide)
private theorem s3_b17_l8_k272_1015 : OddCensus 20906948623622459195189735880607838911856640 14866309540494574204372443379058487001667 ∧ GridScore 10000000 20906948623622459195189735880607838911856640 20392190 :=
  checked_bundle (m:=138) (d:=87) (J:=3) (z:=5) s3_b17_l8_k272_1006.1 s3_b17_l8_k272_1014.2 (by decide)
private theorem s3_b17_l8_k272_1016 : OddCensus 22300745198530623141535718272648361505980416 15526369448613856304900205044790972687985 ∧ GridScore 10000000 22300745198530623141535718272648361505980416 20392655 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1004.1 s3_b17_l8_k272_1015.2 (by decide)
private theorem s3_b17_l8_k272_1017 : OddCensus 25088338348346951034227683056729406694227968 17004462849787042935053914244520107866972 ∧ GridScore 10000000 25088338348346951034227683056729406694227968 20393503 :=
  checked_bundle (m:=139) (d:=87) (J:=3) (z:=5) s3_b17_l8_k272_1001.1 s3_b17_l8_k272_1016.2 (by decide)
private theorem s3_b17_l8_k272_1018 : OddCensus 27875931498163278926919647840810451882475520 19896616396069307572345861931800928802067 ∧ GridScore 10000000 27875931498163278926919647840810451882475520 20394297 :=
  checked_bundle (m:=139) (d:=87) (J:=3) (z:=5) s3_b17_l8_k272_1002.1 s3_b17_l8_k272_1017.2 (by decide)
private theorem s3_b17_l8_k272_1019 : OddCensus 30663524647979606819611612624891497070723072 21183512184462799036087477714596656907044 ∧ GridScore 10000000 30663524647979606819611612624891497070723072 20394988 :=
  checked_bundle (m:=141) (d:=89) (J:=3) (z:=5) s3_b17_l8_k272_1012.1 s3_b17_l8_k272_1018.2 (by decide)
private theorem s3_b17_l8_k272_1020 : OddCensus 33451117797795934712303577408972542258970624 21949079237856546498439361285133785998585 ∧ GridScore 10000000 33451117797795934712303577408972542258970624 20395585 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1009.1 s3_b17_l8_k272_1019.2 (by decide)
private theorem s3_b17_l8_k272_1021 : OddCensus 36238710947612262604995542193053587447218176 25637989612148909329425955206641829234167 ∧ GridScore 10000000 36238710947612262604995542193053587447218176 20396175 :=
  checked_bundle (m:=139) (d:=87) (J:=3) (z:=5) s3_b17_l8_k272_1005.1 s3_b17_l8_k272_1020.2 (by decide)
private theorem s3_b17_l8_k272_1022 : OddCensus 39026304097428590497687506977134632635465728 26568183345693471887217267908031074065485 ∧ GridScore 10000000 39026304097428590497687506977134632635465728 20396699 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1010.1 s3_b17_l8_k272_1021.2 (by decide)
private theorem s3_b17_l8_k272_1023 : OddCensus 41813897247244918390379471761215677823713280 28203781711677680058820817356156592100277 ∧ GridScore 10000000 41813897247244918390379471761215677823713280 20397181 :=
  checked_bundle (m:=139) (d:=87) (J:=3) (z:=5) s3_b17_l8_k272_1006.1 s3_b17_l8_k272_1022.2 (by decide)
private theorem s3_b17_l8_k272_1024 : OddCensus 44601490397061246283071436545296723011960832 30527595032581422739921186655380911785990 ∧ GridScore 10000000 44601490397061246283071436545296723011960832 20397638 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1012.1 s3_b17_l8_k272_1023.2 (by decide)
private theorem s3_b17_l8_k272_1025 : OddCensus 50176676696693902068455366113458813388455936 32831290959988128501870515553344372208383 ∧ GridScore 10000000 50176676696693902068455366113458813388455936 20398456 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1013.1 s3_b17_l8_k272_1024.2 (by decide)
private theorem s3_b17_l8_k272_1026 : OddCensus 55751862996326557853839295681620903764951040 36604538683737216973883792201300149114849 ∧ GridScore 10000000 55751862996326557853839295681620903764951040 20399186 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1014.1 s3_b17_l8_k272_1025.2 (by decide)
private theorem s3_b17_l8_k272_1027 : OddCensus 61327049295959213639223225249782994141446144 39135217192127777393300573060947094413706 ∧ GridScore 10000000 61327049295959213639223225249782994141446144 20399825 :=
  checked_bundle (m:=142) (d:=89) (J:=3) (z:=5) s3_b17_l8_k272_1012.1 s3_b17_l8_k272_1026.2 (by decide)
private theorem s3_b17_l8_k272_1028 : OddCensus 66902235595591869424607154817945084517941248 41343802853088143893012462721126930789459 ∧ GridScore 10000000 66902235595591869424607154817945084517941248 20400387 :=
  checked_bundle (m:=142) (d:=89) (J:=3) (z:=5) s3_b17_l8_k272_1013.1 s3_b17_l8_k272_1027.2 (by decide)
private theorem s3_b17_l8_k272_1029 : OddCensus 72477421895224525209991084386107174894436352 49344588741229830465055711344910010652106 ∧ GridScore 10000000 72477421895224525209991084386107174894436352 20400955 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1018.1 s3_b17_l8_k272_1028.2 (by decide)
private theorem s3_b17_l8_k272_1030 : OddCensus 78052608194857180995375013954269265270931456 52521475402023549302008255375249617922137 ∧ GridScore 10000000 78052608194857180995375013954269265270931456 20401473 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1018.1 s3_b17_l8_k272_1029.2 (by decide)
private theorem s3_b17_l8_k272_1031 : OddCensus 83627794494489836780758943522431355647426560 53903481456863380027987310395828970073754 ∧ GridScore 10000000 83627794494489836780758943522431355647426560 20401934 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1019.1 s3_b17_l8_k272_1030.2 (by decide)
private theorem s3_b17_l8_k272_1032 : OddCensus 89202980794122492566142873090593446023921664 57941045437497185589529177234489330481966 ∧ GridScore 10000000 89202980794122492566142873090593446023921664 20402368 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1020.1 s3_b17_l8_k272_1031.2 (by decide)
private theorem s3_b17_l8_k272_1033 : OddCensus 100353353393387804136910732226917626776911872 64901952739029606519705754424120605034219 ∧ GridScore 10000000 100353353393387804136910732226917626776911872 20403177 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1021.1 s3_b17_l8_k272_1032.2 (by decide)
private theorem s3_b17_l8_k272_1034 : OddCensus 111503725992653115707678591363241807529902080 72281030060607946013639594423972688452239 ∧ GridScore 10000000 111503725992653115707678591363241807529902080 20403898 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1022.1 s3_b17_l8_k272_1033.2 (by decide)
private theorem s3_b17_l8_k272_1035 : OddCensus 122654098591918427278446450499565988282892288 76793855186972433996357375836992706737919 ∧ GridScore 10000000 122654098591918427278446450499565988282892288 20404525 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1025.1 s3_b17_l8_k272_1034.2 (by decide)
private theorem s3_b17_l8_k272_1036 : OddCensus 133804471191183738849214309635890169035882496 80567102910721522468370652484948483644385 ∧ GridScore 10000000 133804471191183738849214309635890169035882496 20405073 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1026.1 s3_b17_l8_k272_1035.2 (by decide)
private theorem s3_b17_l8_k272_1037 : OddCensus 144954843790449050419982168772214349788872704 95405373107611923497066051789734688768287 ∧ GridScore 10000000 144954843790449050419982168772214349788872704 20405622 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1026.1 s3_b17_l8_k272_1036.2 (by decide)
private theorem s3_b17_l8_k272_1038 : OddCensus 156105216389714361990750027908538530541862912 98565015353028590024525434297461458303032 ∧ GridScore 10000000 156105216389714361990750027908538530541862912 20406108 :=
  checked_bundle (m:=142) (d:=89) (J:=3) (z:=5) s3_b17_l8_k272_1023.1 s3_b17_l8_k272_1037.2 (by decide)
private theorem s3_b17_l8_k272_1039 : OddCensus 167255588988979673561517887044862711294853120 104575155736928939377100238423411720747126 ∧ GridScore 10000000 167255588988979673561517887044862711294853120 20406555 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1027.1 s3_b17_l8_k272_1038.2 (by decide)
private theorem s3_b17_l8_k272_1040 : OddCensus 178405961588244985132285746181186892047843328 113232624985923082812954655382054395709581 ∧ GridScore 10000000 178405961588244985132285746181186892047843328 20406979 :=
  checked_bundle (m:=140) (d:=88) (J:=3) (z:=5) s3_b17_l8_k272_1028.1 s3_b17_l8_k272_1039.2 (by decide)
private theorem s3_b17_l8_k272_1041 : OddCensus 200706706786775608273821464453835253553823744 121038019053358308932729332530865988558155 ∧ GridScore 10000000 200706706786775608273821464453835253553823744 20407733 :=
  checked_bundle (m:=142) (d:=89) (J:=3) (z:=5) s3_b17_l8_k272_1026.1 s3_b17_l8_k272_1040.2 (by decide)
private theorem s3_b17_l8_k272_1042 : OddCensus 223007451985306231415357182726483615059804160 137640944290019051345287036778773907097563 ∧ GridScore 10000000 223007451985306231415357182726483615059804160 20408419 :=
  checked_bundle (m:=142) (d:=89) (J:=3) (z:=5) s3_b17_l8_k272_1027.1 s3_b17_l8_k272_1041.2 (by decide)
private theorem s3_b17_l8_k272_1043 : OddCensus 245308197183836854556892900999131976565784576 152827081192998217508679474991417274093291 ∧ GridScore 10000000 245308197183836854556892900999131976565784576 20409043 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1033.1 s3_b17_l8_k272_1042.2 (by decide)
private theorem s3_b17_l8_k272_1044 : OddCensus 267608942382367477698428619271780338071764992 157408461593902342211137577821325835291333 ∧ GridScore 10000000 267608942382367477698428619271780338071764992 20409578 :=
  checked_bundle (m:=144) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1026.1 s3_b17_l8_k272_1043.2 (by decide)
private theorem s3_b17_l8_k272_1045 : OddCensus 289909687580898100839964337544428699577745408 179171695956455187240276565869598377087096 ∧ GridScore 10000000 289909687580898100839964337544428699577745408 20410094 :=
  checked_bundle (m:=142) (d:=89) (J:=3) (z:=5) s3_b17_l8_k272_1030.1 s3_b17_l8_k272_1044.2 (by decide)
private theorem s3_b17_l8_k272_1046 : OddCensus 312210432779428723981500055817077061083725824 186700265754433197732574526546113543061759 ∧ GridScore 10000000 312210432779428723981500055817077061083725824 20410554 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1035.1 s3_b17_l8_k272_1045.2 (by decide)
private theorem s3_b17_l8_k272_1047 : OddCensus 334511177977959347123035774089725422589706240 198663512720199005520938411117099062887476 ∧ GridScore 10000000 334511177977959347123035774089725422589706240 20410979 :=
  checked_bundle (m:=142) (d:=89) (J:=3) (z:=5) s3_b17_l8_k272_1032.1 s3_b17_l8_k272_1046.2 (by decide)
private theorem s3_b17_l8_k272_1048 : OddCensus 356811923176489970264571492362373784095686656 219696666750001608444255911694991310680280 ∧ GridScore 10000000 356811923176489970264571492362373784095686656 20411390 :=
  checked_bundle (m:=142) (d:=89) (J:=3) (z:=5) s3_b17_l8_k272_1033.1 s3_b17_l8_k272_1047.2 (by decide)
private theorem s3_b17_l8_k272_1049 : OddCensus 401413413573551216547642928907670507107647488 236462848417881855860560819274356724335734 ∧ GridScore 10000000 401413413573551216547642928907670507107647488 20412127 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1039.1 s3_b17_l8_k272_1048.2 (by decide)
private theorem s3_b17_l8_k272_1050 : OddCensus 446014903970612462830714365452967230119608320 267101599780368152043658666374823566562957 ∧ GridScore 10000000 446014903970612462830714365452967230119608320 20412793 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1040.1 s3_b17_l8_k272_1049.2 (by decide)
private theorem s3_b17_l8_k272_1051 : OddCensus 490616394367673709113785801998263953131569152 284630864306450741652810958483666104886759 ∧ GridScore 10000000 490616394367673709113785801998263953131569152 20413374 :=
  checked_bundle (m:=145) (d:=91) (J:=3) (z:=5) s3_b17_l8_k272_1037.1 s3_b17_l8_k272_1050.2 (by decide)
private theorem s3_b17_l8_k272_1052 : OddCensus 535217884764734955396857238543560676143529984 293800646935767757532845145117343136865598 ∧ GridScore 10000000 535217884764734955396857238543560676143529984 20413874 :=
  checked_bundle (m:=145) (d:=91) (J:=3) (z:=5) s3_b17_l8_k272_1039.1 s3_b17_l8_k272_1051.2 (by decide)
private theorem s3_b17_l8_k272_1053 : OddCensus 579819375161796201679928675088857399155490816 350658620214427592233870346267834779476203 ∧ GridScore 10000000 579819375161796201679928675088857399155490816 20414378 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1043.1 s3_b17_l8_k272_1052.2 (by decide)
private theorem s3_b17_l8_k272_1054 : OddCensus 624420865558857447963000111634154122167451648 371947843574062397246777782800370212317595 ∧ GridScore 10000000 624420865558857447963000111634154122167451648 20414837 :=
  checked_bundle (m:=142) (d:=89) (J:=3) (z:=5) s3_b17_l8_k272_1039.1 s3_b17_l8_k272_1053.2 (by decide)
private theorem s3_b17_l8_k272_1055 : OddCensus 669022355955918694246071548179450845179412480 377221282728823869683571879239567507939013 ∧ GridScore 10000000 669022355955918694246071548179450845179412480 20415240 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1044.1 s3_b17_l8_k272_1054.2 (by decide)
private theorem s3_b17_l8_k272_1056 : OddCensus 713623846352979940529142984724747568191373312 420965799204868867459954297429664216999544 ∧ GridScore 10000000 713623846352979940529142984724747568191373312 20415634 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1045.1 s3_b17_l8_k272_1055.2 (by decide)
private theorem s3_b17_l8_k272_1057 : OddCensus 802826827147102433095285857815341014215294976 462438898082104838487859572818989070064692 ∧ GridScore 10000000 802826827147102433095285857815341014215294976 20416355 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1047.1 s3_b17_l8_k272_1056.2 (by decide)
private theorem s3_b17_l8_k272_1058 : OddCensus 892029807941224925661428730905934460239216640 526797816420116812672305522407709597612272 ∧ GridScore 10000000 892029807941224925661428730905934460239216640 20417012 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1048.1 s3_b17_l8_k272_1057.2 (by decide)
private theorem s3_b17_l8_k272_1059 : OddCensus 981232788735347418227571603996527906263138304 557622678354132823551766379257461209324040 ∧ GridScore 10000000 981232788735347418227571603996527906263138304 20417581 :=
  checked_bundle (m:=145) (d:=91) (J:=3) (z:=5) s3_b17_l8_k272_1045.1 s3_b17_l8_k272_1058.2 (by decide)
private theorem s3_b17_l8_k272_1060 : OddCensus 1070435769529469910793714477087121352287059968 577114495117876641832428224504961895124420 ∧ GridScore 10000000 1070435769529469910793714477087121352287059968 20418072 :=
  checked_bundle (m:=145) (d:=91) (J:=3) (z:=5) s3_b17_l8_k272_1047.1 s3_b17_l8_k272_1059.2 (by decide)
private theorem s3_b17_l8_k272_1061 : OddCensus 1159638750323592403359857350177714798310981632 679228901243889567492506845135247606481044 ∧ GridScore 10000000 1159638750323592403359857350177714798310981632 20418561 :=
  checked_bundle (m:=142) (d:=89) (J:=3) (z:=5) s3_b17_l8_k272_1046.1 s3_b17_l8_k272_1060.2 (by decide)
private theorem s3_b17_l8_k272_1062 : OddCensus 1248841731117714895926000223268308244334903296 702275224462801643850436131178325282917351 ∧ GridScore 10000000 1248841731117714895926000223268308244334903296 20418994 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1051.1 s3_b17_l8_k272_1061.2 (by decide)
private theorem s3_b17_l8_k272_1063 : OddCensus 1338044711911837388492143096358901690358824960 733426289205610812477713747953826482160958 ∧ GridScore 10000000 1338044711911837388492143096358901690358824960 20419386 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1052.1 s3_b17_l8_k272_1062.2 (by decide)
private theorem s3_b17_l8_k272_1064 : OddCensus 1427247692705959881058285969449495136382746624 820229230378528257363229699642060711872153 ∧ GridScore 10000000 1427247692705959881058285969449495136382746624 20419770 :=
  checked_bundle (m:=146) (d:=92) (J:=3) (z:=5) s3_b17_l8_k272_1055.1 s3_b17_l8_k272_1063.2 (by decide)
private theorem s3_b17_l8_k272_1065 : OddCensus 1605653654294204866190571715630682028430589952 852307337902967196120045678565460353242175 ∧ GridScore 10000000 1605653654294204866190571715630682028430589952 20420434 :=
  checked_bundle (m:=145) (d:=91) (J:=3) (z:=5) s3_b17_l8_k272_1051.1 s3_b17_l8_k272_1064.2 (by decide)
private theorem s3_b17_l8_k272_1066 : OddCensus 1784059615882449851322857461811868920478433280 956089866131703621077952318546103093280250 ∧ GridScore 10000000 1784059615882449851322857461811868920478433280 20421030 :=
  checked_bundle (m:=145) (d:=91) (J:=3) (z:=5) s3_b17_l8_k272_1052.1 s3_b17_l8_k272_1065.2 (by decide)
private theorem s3_b17_l8_k272_1067 : OddCensus 1962465577470694836455143207993055812526276608 1079970024243111715219745029126183026207661 ∧ GridScore 10000000 1962465577470694836455143207993055812526276608 20421581 :=
  checked_bundle (m:=147) (d:=92) (J:=3) (z:=5) s3_b17_l8_k272_1050.1 s3_b17_l8_k272_1066.2 (by decide)
private theorem s3_b17_l8_k272_1068 : OddCensus 2140871539058939821587428954174242704574119936 1097499288769194304828897321235025564531463 ∧ GridScore 10000000 2140871539058939821587428954174242704574119936 20422048 :=
  checked_bundle (m:=147) (d:=92) (J:=3) (z:=5) s3_b17_l8_k272_1051.1 s3_b17_l8_k272_1067.2 (by decide)
private theorem s3_b17_l8_k272_1069 : OddCensus 2319277500647184806719714700355429596621963264 1272480509599643549160806377552355589532668 ∧ GridScore 10000000 2319277500647184806719714700355429596621963264 20422506 :=
  checked_bundle (m:=145) (d:=91) (J:=3) (z:=5) s3_b17_l8_k272_1056.1 s3_b17_l8_k272_1068.2 (by decide)
private theorem s3_b17_l8_k272_1070 : OddCensus 2497683462235429791852000446536616488669806592 1392274598748059693713658313373959510610464 ∧ GridScore 10000000 2497683462235429791852000446536616488669806592 20422935 :=
  checked_bundle (m:=143) (d:=90) (J:=3) (z:=5) s3_b17_l8_k272_1059.1 s3_b17_l8_k272_1069.2 (by decide)
private theorem s3_b17_l8_k272_1071 : OddCensus 2676089423823674776984286192717803380717649920 1408566354076298929266584106288646150657052 ∧ GridScore 10000000 2676089423823674776984286192717803380717649920 20423311 :=
  checked_bundle (m:=145) (d:=91) (J:=3) (z:=5) s3_b17_l8_k272_1057.1 s3_b17_l8_k272_1070.2 (by decide)
private theorem s3_b17_l8_k272_1072 : OddCensus 2854495385411919762116571938898990272765493248 1567538018013730312528902509224332386263868 ∧ GridScore 10000000 2854495385411919762116571938898990272765493248 20423678 :=
  checked_bundle (m:=145) (d:=91) (J:=3) (z:=5) s3_b17_l8_k272_1058.1 s3_b17_l8_k272_1071.2 (by decide)
private theorem s3_b17_l8_k272_1073 : OddCensus 3211307308588409732381143431261364056861179904 1692975625547165732486235819421049706034872 ∧ GridScore 10000000 3211307308588409732381143431261364056861179904 20424337 :=
  checked_bundle (m:=145) (d:=91) (J:=3) (z:=5) s3_b17_l8_k272_1059.1 s3_b17_l8_k272_1072.2 (by decide)
private theorem s3_b17_l8_k272_1074 : OddCensus 3568119231764899702645714923623737840956866560 1885992549085610767372580592837944495752835 ∧ GridScore 10000000 3568119231764899702645714923623737840956866560 20424925 :=
  checked_bundle (m:=146) (d:=92) (J:=3) (z:=5) s3_b17_l8_k272_1065.1 s3_b17_l8_k272_1073.2 (by decide)
private theorem s3_b17_l8_k272_1075 : OddCensus 3924931154941389672910286415986111625052553216 2005613890276133768600038213296784720623924 ∧ GridScore 10000000 3924931154941389672910286415986111625052553216 20425436 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1063.1 s3_b17_l8_k272_1074.2 (by decide)
private theorem s3_b17_l8_k272_1076 : OddCensus 4281743078117879643174857908348485409148239872 2092416831449051213485554164985018950335119 ∧ GridScore 10000000 4281743078117879643174857908348485409148239872 20425881 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1064.1 s3_b17_l8_k272_1075.2 (by decide)
private theorem s3_b17_l8_k272_1077 : OddCensus 4638555001294369613439429400710859193243926528 2426523131718307467867870782442505176330883 ∧ GridScore 10000000 4638555001294369613439429400710859193243926528 20426317 :=
  checked_bundle (m:=146) (d:=92) (J:=3) (z:=5) s3_b17_l8_k272_1068.1 s3_b17_l8_k272_1076.2 (by decide)
private theorem s3_b17_l8_k272_1078 : OddCensus 4995366924470859583704000893073232977339613184 2649949504291935968599622292157808806367659 ∧ GridScore 10000000 4995366924470859583704000893073232977339613184 20426726 :=
  checked_bundle (m:=145) (d:=91) (J:=3) (z:=5) s3_b17_l8_k272_1065.1 s3_b17_l8_k272_1077.2 (by decide)
private theorem s3_b17_l8_k272_1079 : OddCensus 5352178847647349553968572385435606761435299840 2744562249891355377677494745504774514426895 ∧ GridScore 10000000 5352178847647349553968572385435606761435299840 20427093 :=
  checked_bundle (m:=145) (d:=91) (J:=3) (z:=5) s3_b17_l8_k272_1065.1 s3_b17_l8_k272_1078.2 (by decide)
private theorem s3_b17_l8_k272_1080 : OddCensus 5708990770823839524233143877797980545530986496 2988251425848896149403231727140620383902110 ∧ GridScore 10000000 5708990770823839524233143877797980545530986496 20427442 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1067.1 s3_b17_l8_k272_1079.2 (by decide)
private theorem s3_b17_l8_k272_1081 : OddCensus 6422614617176819464762286862522728113722359808 3258834503766758946891488787896139090806265 ∧ GridScore 10000000 6422614617176819464762286862522728113722359808 20428077 :=
  checked_bundle (m:=147) (d:=92) (J:=3) (z:=5) s3_b17_l8_k272_1064.1 s3_b17_l8_k272_1080.2 (by decide)
private theorem s3_b17_l8_k272_1082 : OddCensus 7136238463529799405291429847247475681913733120 3652043419953518349931453561603099682130835 ∧ GridScore 10000000 7136238463529799405291429847247475681913733120 20428646 :=
  checked_bundle (m:=145) (d:=91) (J:=3) (z:=5) s3_b17_l8_k272_1068.1 s3_b17_l8_k272_1081.2 (by decide)
private theorem s3_b17_l8_k272_1083 : OddCensus 7849862309882779345820572831972223250105106432 3952941556217344841511233036974562627582984 ∧ GridScore 10000000 7849862309882779345820572831972223250105106432 20429150 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1071.1 s3_b17_l8_k272_1082.2 (by decide)
private theorem s3_b17_l8_k272_1084 : OddCensus 8563486156235759286349715816696970818296479744 4076483841032442905368484780301763518145959 ∧ GridScore 10000000 8563486156235759286349715816696970818296479744 20429583 :=
  checked_bundle (m:=149) (d:=94) (J:=3) (z:=5) s3_b17_l8_k272_1076.1 s3_b17_l8_k272_1083.2 (by decide)
private theorem s3_b17_l8_k272_1085 : OddCensus 9277110002588739226878858801421718386487853056 4746200384067631406444785126881782500032969 ∧ GridScore 10000000 9277110002588739226878858801421718386487853056 20430010 :=
  checked_bundle (m:=146) (d:=92) (J:=3) (z:=5) s3_b17_l8_k272_1076.1 s3_b17_l8_k272_1084.2 (by decide)
private theorem s3_b17_l8_k272_1086 : OddCensus 9990733848941719167408001786146465954679226368 5066461551761918157678391756195340091910250 ∧ GridScore 10000000 9990733848941719167408001786146465954679226368 20430401 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1074.1 s3_b17_l8_k272_1085.2 (by decide)
private theorem s3_b17_l8_k272_1087 : OddCensus 10704357695294699107937144770871213522870599680 5456616721061777509594090127130756808833984 ∧ GridScore 10000000 10704357695294699107937144770871213522870599680 20430766 :=
  checked_bundle (m:=147) (d:=92) (J:=3) (z:=5) s3_b17_l8_k272_1070.1 s3_b17_l8_k272_1086.2 (by decide)
private theorem s3_b17_l8_k272_1088 : OddCensus 11417981541647679048466287755595961091061972992 5803581363848234867638561988720771003067462 ∧ GridScore 10000000 11417981541647679048466287755595961091061972992 20431105 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1075.1 s3_b17_l8_k272_1087.2 (by decide)
private theorem s3_b17_l8_k272_1089 : OddCensus 12845229234353638929524573725045456227444719616 5908979634660620081852527561013893665724017 ∧ GridScore 10000000 12845229234353638929524573725045456227444719616 20431681 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1076.1 s3_b17_l8_k272_1088.2 (by decide)
private theorem s3_b17_l8_k272_1090 : OddCensus 14272476927059598810582859694494951363827466240 7102606108038766315027757920858162640988040 ∧ GridScore 10000000 14272476927059598810582859694494951363827466240 20432234 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1078.1 s3_b17_l8_k272_1089.2 (by decide)
private theorem s3_b17_l8_k272_1091 : OddCensus 15699724619765558691641145663944446500210212864 7474930298243137359020830630719491533491800 ∧ GridScore 10000000 15699724619765558691641145663944446500210212864 20432711 :=
  checked_bundle (m:=150) (d:=94) (J:=3) (z:=5) s3_b17_l8_k272_1075.1 s3_b17_l8_k272_1090.2 (by decide)
private theorem s3_b17_l8_k272_1092 : OddCensus 17126972312471518572699431633393941636592959488 7561733239416054803906346582407725763202995 ∧ GridScore 10000000 17126972312471518572699431633393941636592959488 20433113 :=
  checked_bundle (m:=150) (d:=94) (J:=3) (z:=5) s3_b17_l8_k272_1076.1 s3_b17_l8_k272_1091.2 (by decide)
private theorem s3_b17_l8_k272_1093 : OddCensus 18554220005177478453757717602843436772975706112 8983678708584112249441948881939451163889612 ∧ GridScore 10000000 18554220005177478453757717602843436772975706112 20433517 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1081.1 s3_b17_l8_k272_1092.2 (by decide)
private theorem s3_b17_l8_k272_1094 : OddCensus 19981467697883438334816003572292931909358452736 9994386095666665361214626267713002441500305 ∧ GridScore 10000000 19981467697883438334816003572292931909358452736 20433902 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1082.1 s3_b17_l8_k272_1093.2 (by decide)
private theorem s3_b17_l8_k272_1095 : OddCensus 21408715390589398215874289541742427045741199360 10012981425306133130543075888317890874445665 ∧ GridScore 10000000 21408715390589398215874289541742427045741199360 20434237 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1082.1 s3_b17_l8_k272_1094.2 (by decide)
private theorem s3_b17_l8_k272_1096 : OddCensus 22835963083295358096932575511191922182123945984 10949973362105221100184017596360832939129297 ∧ GridScore 10000000 22835963083295358096932575511191922182123945984 20434557 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1083.1 s3_b17_l8_k272_1095.2 (by decide)
private theorem s3_b17_l8_k272_1097 : OddCensus 25690458468707277859049147450090912454889439232 11709609447455580642102431572359512948923755 ∧ GridScore 10000000 25690458468707277859049147450090912454889439232 20435127 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1084.1 s3_b17_l8_k272_1096.2 (by decide)
private theorem s3_b17_l8_k272_1098 : OddCensus 28544953854119197621165719388989902727654932480 13878858559075652926967652367740575662619547 ∧ GridScore 10000000 28544953854119197621165719388989902727654932480 20435668 :=
  checked_bundle (m:=146) (d:=92) (J:=3) (z:=5) s3_b17_l8_k272_1089.1 s3_b17_l8_k272_1097.2 (by decide)
private theorem s3_b17_l8_k272_1099 : OddCensus 31399449239531117383282291327888893000420425728 14461818611048950629636688953741720594419551 ∧ GridScore 10000000 31399449239531117383282291327888893000420425728 20436129 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1089.1 s3_b17_l8_k272_1098.2 (by decide)
private theorem s3_b17_l8_k272_1100 : OddCensus 34253944624943037145398863266787883273185918976 14461818611048950629636688953741720594419551 ∧ GridScore 10000000 34253944624943037145398863266787883273185918976 20436513 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1089.1 s3_b17_l8_k272_1099.2 (by decide)
private theorem s3_b17_l8_k272_1101 : OddCensus 37108440010354956907515435205686873545951412224 17340072714655858917624998128495629378945351 ∧ GridScore 10000000 37108440010354956907515435205686873545951412224 20436903 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1089.1 s3_b17_l8_k272_1100.2 (by decide)
private theorem s3_b17_l8_k272_1102 : OddCensus 39962935395766876669632007144585863818716905472 18739752571679427133730372799752107124079940 ∧ GridScore 10000000 39962935395766876669632007144585863818716905472 20437264 :=
  checked_bundle (m:=150) (d:=94) (J:=3) (z:=5) s3_b17_l8_k272_1086.1 s3_b17_l8_k272_1101.2 (by decide)
private theorem s3_b17_l8_k272_1103 : OddCensus 42817430781178796431748579083484854091482398720 19824482118743995876251002574287745025617700 ∧ GridScore 10000000 42817430781178796431748579083484854091482398720 20437595 :=
  checked_bundle (m:=148) (d:=93) (J:=3) (z:=5) s3_b17_l8_k272_1090.1 s3_b17_l8_k272_1102.2 (by decide)
private theorem s3_b17_l8_k272_1104 : OddCensus 45671926166590716193865151022383844364247891968 20390991703998550625582588671499466156246296 ∧ GridScore 10000000 45671926166590716193865151022383844364247891968 20437893 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1092.1 s3_b17_l8_k272_1103.2 (by decide)
private theorem s3_b17_l8_k272_1105 : OddCensus 51380916937414555718098294900181824909778878464 22316928858561630853114904813282014104327645 ∧ GridScore 10000000 51380916937414555718098294900181824909778878464 20438436 :=
  checked_bundle (m:=150) (d:=94) (J:=3) (z:=5) s3_b17_l8_k272_1089.1 s3_b17_l8_k272_1104.2 (by decide)
private theorem s3_b17_l8_k272_1106 : OddCensus 57089907708238395242331438777979805455309864960 26245213535923278881500531381837636486025606 ∧ GridScore 10000000 57089907708238395242331438777979805455309864960 20438947 :=
  checked_bundle (m:=150) (d:=94) (J:=3) (z:=5) s3_b17_l8_k272_1090.1 s3_b17_l8_k272_1105.2 (by decide)
private theorem s3_b17_l8_k272_1107 : OddCensus 62798898479062234766564582655777786000840851456 28815287400232241737670754357815166806314823 ∧ GridScore 10000000 62798898479062234766564582655777786000840851456 20439406 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1097.1 s3_b17_l8_k272_1106.2 (by decide)
private theorem s3_b17_l8_k272_1108 : OddCensus 68507889249886074290797726533575766546371837952 28815287400232241737670754357815166806314823 ∧ GridScore 10000000 68507889249886074290797726533575766546371837952 20439789 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1097.1 s3_b17_l8_k272_1107.2 (by decide)
private theorem s3_b17_l8_k272_1109 : OddCensus 74216880020709913815030870411373747091902824448 33595602544435628406335514760341631821795054 ∧ GridScore 10000000 74216880020709913815030870411373747091902824448 20440167 :=
  checked_bundle (m:=150) (d:=94) (J:=3) (z:=5) s3_b17_l8_k272_1093.1 s3_b17_l8_k272_1108.2 (by decide)
private theorem s3_b17_l8_k272_1110 : OddCensus 79925870791533753339264014289171727637433810944 35843916052019776999097092435561287916158386 ∧ GridScore 10000000 79925870791533753339264014289171727637433810944 20440512 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1099.1 s3_b17_l8_k272_1109.2 (by decide)
private theorem s3_b17_l8_k272_1111 : OddCensus 85634861562357592863497158166969708182964797440 37359563465141151082647037975431424938785045 ∧ GridScore 10000000 85634861562357592863497158166969708182964797440 20440824 :=
  checked_bundle (m:=150) (d:=94) (J:=3) (z:=5) s3_b17_l8_k272_1095.1 s3_b17_l8_k272_1110.2 (by decide)
private theorem s3_b17_l8_k272_1112 : OddCensus 91343852333181432387730302044767688728495783936 39995731036868279463149199508859133853538713 ∧ GridScore 10000000 91343852333181432387730302044767688728495783936 20441116 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1100.1 s3_b17_l8_k272_1111.2 (by decide)
private theorem s3_b17_l8_k272_1113 : OddCensus 102761833874829111436196589800363649819557756928 44398269500844418777082856977935587910166542 ∧ GridScore 10000000 102761833874829111436196589800363649819557756928 20441657 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1102.1 s3_b17_l8_k272_1112.2 (by decide)
private theorem s3_b17_l8_k272_1114 : OddCensus 114179815416476790484662877555959610910619729920 49759418536103152793495567448835139276052069 ∧ GridScore 10000000 114179815416476790484662877555959610910619729920 20442142 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1103.1 s3_b17_l8_k272_1113.2 (by decide)
private theorem s3_b17_l8_k272_1115 : OddCensus 125597796958124469533129165311555572001681702912 54137909778636253565902183079185926464828843 ∧ GridScore 10000000 125597796958124469533129165311555572001681702912 20442574 :=
  checked_bundle (m:=153) (d:=96) (J:=3) (z:=5) s3_b17_l8_k272_1101.1 s3_b17_l8_k272_1114.2 (by decide)
private theorem s3_b17_l8_k272_1116 : OddCensus 137015778499772148581595453067151533092743675904 55537589635659821782007557750442404209963432 ∧ GridScore 10000000 137015778499772148581595453067151533092743675904 20442943 :=
  checked_bundle (m:=153) (d:=96) (J:=3) (z:=5) s3_b17_l8_k272_1102.1 s3_b17_l8_k272_1115.2 (by decide)
private theorem s3_b17_l8_k272_1117 : OddCensus 148433760041419827630061740822747494183805648896 64732988929670766346529257649112857665155509 ∧ GridScore 10000000 148433760041419827630061740822747494183805648896 20443307 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1106.1 s3_b17_l8_k272_1116.2 (by decide)
private theorem s3_b17_l8_k272_1118 : OddCensus 159851741583067506678528028578343455274867621888 70698258447365961242727900765267821846324762 ∧ GridScore 10000000 159851741583067506678528028578343455274867621888 20443648 :=
  checked_bundle (m:=150) (d:=94) (J:=3) (z:=5) s3_b17_l8_k272_1102.1 s3_b17_l8_k272_1117.2 (by decide)
private theorem s3_b17_l8_k272_1119 : OddCensus 171269723124715185726994316333939416365929594880 71579482282173894476591561321454301449792493 ∧ GridScore 10000000 171269723124715185726994316333939416365929594880 20443947 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1108.1 s3_b17_l8_k272_1118.2 (by decide)
private theorem s3_b17_l8_k272_1120 : OddCensus 182687704666362864775460604089535377456991567872 75855901770368059750483642017818214914140260 ∧ GridScore 10000000 182687704666362864775460604089535377456991567872 20444224 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1108.1 s3_b17_l8_k272_1119.2 (by decide)
private theorem s3_b17_l8_k272_1121 : OddCensus 205523667749658222872393179600727299639115513856 87160949910349760285802060791928249488331590 ∧ GridScore 10000000 205523667749658222872393179600727299639115513856 20444755 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1110.1 s3_b17_l8_k272_1120.2 (by decide)
private theorem s3_b17_l8_k272_1122 : OddCensus 228359630832953580969325755111919221821239459840 97104831796513802107296194101460145912686343 ∧ GridScore 10000000 228359630832953580969325755111919221821239459840 20445228 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1111.1 s3_b17_l8_k272_1121.2 (by decide)
private theorem s3_b17_l8_k272_1123 : OddCensus 251195593916248939066258330623111144003363405824 107191276672396417702889884661722225993562038 ∧ GridScore 10000000 251195593916248939066258330623111144003363405824 20445655 :=
  checked_bundle (m:=153) (d:=96) (J:=3) (z:=5) s3_b17_l8_k272_1109.1 s3_b17_l8_k272_1122.2 (by decide)
private theorem s3_b17_l8_k272_1124 : OddCensus 274031556999544297163190906134303066185487351808 109439590179980566295651462336941882087925370 ∧ GridScore 10000000 274031556999544297163190906134303066185487351808 20446019 :=
  checked_bundle (m:=153) (d:=96) (J:=3) (z:=5) s3_b17_l8_k272_1110.1 s3_b17_l8_k272_1123.2 (by decide)
private theorem s3_b17_l8_k272_1125 : OddCensus 296867520082839655260123481645494988367611297792 126610364820252464913713046360319514107344435 ∧ GridScore 10000000 296867520082839655260123481645494988367611297792 20446375 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1114.1 s3_b17_l8_k272_1124.2 (by decide)
private theorem s3_b17_l8_k272_1126 : OddCensus 319703483166135013357056057156686910549735243776 131990323696819266083842161885584876568247443 ∧ GridScore 10000000 319703483166135013357056057156686910549735243776 20446693 :=
  checked_bundle (m:=153) (d:=96) (J:=3) (z:=5) s3_b17_l8_k272_1112.1 s3_b17_l8_k272_1125.2 (by decide)
private theorem s3_b17_l8_k272_1127 : OddCensus 342539446249430371453988632667878832731859189760 141065979399543127259849171677720673496918772 ∧ GridScore 10000000 342539446249430371453988632667878832731859189760 20446988 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1116.1 s3_b17_l8_k272_1126.2 (by decide)
private theorem s3_b17_l8_k272_1128 : OddCensus 365375409332725729550921208179070754913983135744 149494213872585794997793359447382432898646866 ∧ GridScore 10000000 365375409332725729550921208179070754913983135744 20447261 :=
  checked_bundle (m:=151) (d:=95) (J:=3) (z:=5) s3_b17_l8_k272_1116.1 s3_b17_l8_k272_1127.2 (by decide)
private theorem s3_b17_l8_k272_1129 : OddCensus 411047335499316445744786359201454599278231027712 164531420970577437510733737931256817722479319 ∧ GridScore 10000000 411047335499316445744786359201454599278231027712 20447762 :=
  checked_bundle (m:=153) (d:=96) (J:=3) (z:=5) s3_b17_l8_k272_1115.1 s3_b17_l8_k272_1128.2 (by decide)
private theorem s3_b17_l8_k272_1130 : OddCensus 456719261665907161938651510223838443642478919680 184330019359591203050977705077858444010555654 ∧ GridScore 10000000 456719261665907161938651510223838443642478919680 20448211 :=
  checked_bundle (m:=153) (d:=96) (J:=3) (z:=5) s3_b17_l8_k272_1116.1 s3_b17_l8_k272_1129.2 (by decide)
private theorem s3_b17_l8_k272_1131 : OddCensus 502391187832497878132516661246222288006726811648 207784401366155098757100563210635837396946151 ∧ GridScore 10000000 502391187832497878132516661246222288006726811648 20448625 :=
  checked_bundle (m:=155) (d:=97) (J:=3) (z:=5) s3_b17_l8_k272_1114.1 s3_b17_l8_k272_1130.2 (by decide)
private theorem s3_b17_l8_k272_1132 : OddCensus 548063113999088594326381812268606132370974703616 212162892608688199529507178840986624585722925 ∧ GridScore 10000000 548063113999088594326381812268606132370974703616 20448977 :=
  checked_bundle (m:=155) (d:=97) (J:=3) (z:=5) s3_b17_l8_k272_1115.1 s3_b17_l8_k272_1131.2 (by decide)
private theorem s3_b17_l8_k272_1133 : OddCensus 593735040165679310520246963290989976735222595584 237169749070085670393838893599560638336268207 ∧ GridScore 10000000 593735040165679310520246963290989976735222595584 20449310 :=
  checked_bundle (m:=153) (d:=96) (J:=3) (z:=5) s3_b17_l8_k272_1119.1 s3_b17_l8_k272_1132.2 (by decide)
private theorem s3_b17_l8_k272_1134 : OddCensus 639406966332270026714112114313373821099470487552 253186708043103218708011943435868917808347465 ∧ GridScore 10000000 639406966332270026714112114313373821099470487552 20449615 :=
  checked_bundle (m:=154) (d:=97) (J:=3) (z:=5) s3_b17_l8_k272_1124.1 s3_b17_l8_k272_1133.2 (by decide)
private theorem s3_b17_l8_k272_1135 : OddCensus 685078892498860742907977265335757665463718379520 271150135230251733527187985545379734917749050 ∧ GridScore 10000000 685078892498860742907977265335757665463718379520 20449898 :=
  checked_bundle (m:=153) (d:=96) (J:=3) (z:=5) s3_b17_l8_k272_1121.1 s3_b17_l8_k272_1134.2 (by decide)
private theorem s3_b17_l8_k272_1136 : OddCensus 730750818665451459101842416358141509827966271488 289549053762241930851326578020724883460690796 ∧ GridScore 10000000 730750818665451459101842416358141509827966271488 20450163 :=
  checked_bundle (m:=153) (d:=96) (J:=3) (z:=5) s3_b17_l8_k272_1121.1 s3_b17_l8_k272_1135.2 (by decide)
private theorem s3_b17_l8_k272_1137 : OddCensus 822094670998632891489572718402909198556462055424 321990755308332977892625936766094875763153380 ∧ GridScore 10000000 822094670998632891489572718402909198556462055424 20450653 :=
  checked_bundle (m:=154) (d:=97) (J:=3) (z:=5) s3_b17_l8_k272_1128.1 s3_b17_l8_k272_1136.2 (by decide)
private theorem s3_b17_l8_k272_1138 : OddCensus 913438523331814323877303020447676887284957839360 365777385978949150888038411469754667731070252 ∧ GridScore 10000000 913438523331814323877303020447676887284957839360 20451098 :=
  checked_bundle (m:=154) (d:=97) (J:=3) (z:=5) s3_b17_l8_k272_1129.1 s3_b17_l8_k272_1137.2 (by decide)
private theorem s3_b17_l8_k272_1139 : OddCensus 1004782375664995756265033322492444576013453623296 379556094288351968829016023005953816078404213 ∧ GridScore 10000000 1004782375664995756265033322492444576013453623296 20451476 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1126.1 s3_b17_l8_k272_1138.2 (by decide)
private theorem s3_b17_l8_k272_1140 : OddCensus 1096126227998177188652763624537212264741949407232 397059984464118497742967220567751372408803636 ∧ GridScore 10000000 1096126227998177188652763624537212264741949407232 20451806 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1128.1 s3_b17_l8_k272_1139.2 (by decide)
private theorem s3_b17_l8_k272_1141 : OddCensus 1187470080331358621040493926581979953470445191168 466529213519775873099349429188704501693705922 ∧ GridScore 10000000 1187470080331358621040493926581979953470445191168 20452134 :=
  checked_bundle (m:=154) (d:=97) (J:=3) (z:=5) s3_b17_l8_k272_1131.1 s3_b17_l8_k272_1140.2 (by decide)
private theorem s3_b17_l8_k272_1142 : OddCensus 1278813932664540053428224228626747642198940975104 498822094396578339826021074521368323872960474 ∧ GridScore 10000000 1278813932664540053428224228626747642198940975104 20452435 :=
  checked_bundle (m:=154) (d:=97) (J:=3) (z:=5) s3_b17_l8_k272_1132.1 s3_b17_l8_k272_1141.2 (by decide)
private theorem s3_b17_l8_k272_1143 : OddCensus 1370157784997721485815954530671515330927436759040 524663984796330975218559855797414709777112397 ∧ GridScore 10000000 1370157784997721485815954530671515330927436759040 20452709 :=
  checked_bundle (m:=154) (d:=97) (J:=3) (z:=5) s3_b17_l8_k272_1133.1 s3_b17_l8_k272_1142.2 (by decide)
private theorem s3_b17_l8_k272_1144 : OddCensus 1461501637330902918203684832716283019655932542976 568765196873092441061981410519821795132482591 ∧ GridScore 10000000 1461501637330902918203684832716283019655932542976 20452969 :=
  checked_bundle (m:=153) (d:=96) (J:=3) (z:=5) s3_b17_l8_k272_1129.1 s3_b17_l8_k272_1143.2 (by decide)
private theorem s3_b17_l8_k272_1145 : OddCensus 1644189341997265782979145436805818397112924110848 623569162362741632888608346732784527261329112 ∧ GridScore 10000000 1644189341997265782979145436805818397112924110848 20453444 :=
  checked_bundle (m:=155) (d:=97) (J:=3) (z:=5) s3_b17_l8_k272_1128.1 s3_b17_l8_k272_1144.2 (by decide)
private theorem s3_b17_l8_k272_1146 : OddCensus 1826877046663628647754606040895353774569915678720 708933692972423527281249175675305635245150067 ∧ GridScore 10000000 1826877046663628647754606040895353774569915678720 20453876 :=
  checked_bundle (m:=153) (d:=96) (J:=3) (z:=5) s3_b17_l8_k272_1132.1 s3_b17_l8_k272_1145.2 (by decide)
private theorem s3_b17_l8_k272_1147 : OddCensus 2009564751329991512530066644984889152026907246592 748318249226168624198359665676606796828661005 ∧ GridScore 10000000 2009564751329991512530066644984889152026907246592 20454249 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1134.1 s3_b17_l8_k272_1146.2 (by decide)
private theorem s3_b17_l8_k272_1148 : OddCensus 2192252455996354377305527249074424529483898814464 783604546311109945294458585612119607807076766 ∧ GridScore 10000000 2192252455996354377305527249074424529483898814464 20454574 :=
  checked_bundle (m:=157) (d:=99) (J:=3) (z:=5) s3_b17_l8_k272_1140.1 s3_b17_l8_k272_1147.2 (by decide)
private theorem s3_b17_l8_k272_1149 : OddCensus 2374940160662717242080987853163959906940890382336 896210684657238352985306688444618772518317114 ∧ GridScore 10000000 2374940160662717242080987853163959906940890382336 20454889 :=
  checked_bundle (m:=154) (d:=97) (J:=3) (z:=5) s3_b17_l8_k272_1139.1 s3_b17_l8_k272_1148.2 (by decide)
private theorem s3_b17_l8_k272_1150 : OddCensus 2557627865329080106856448457253495284397881950208 940905181787164734755560589567017224538545305 ∧ GridScore 10000000 2557627865329080106856448457253495284397881950208 20455172 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1137.1 s3_b17_l8_k272_1149.2 (by decide)
private theorem s3_b17_l8_k272_1151 : OddCensus 2740315569995442971631909061343030661854873518080 1027294663220345400211863872408564128940738617 ∧ GridScore 10000000 2740315569995442971631909061343030661854873518080 20455440 :=
  checked_bundle (m:=155) (d:=97) (J:=3) (z:=5) s3_b17_l8_k272_1133.1 s3_b17_l8_k272_1150.2 (by decide)
private theorem s3_b17_l8_k272_1152 : OddCensus 2923003274661805836407369665432566039311865085952 1113144252183911462830585413205936263109648458 ∧ GridScore 10000000 2923003274661805836407369665432566039311865085952 20455694 :=
  checked_bundle (m:=153) (d:=96) (J:=3) (z:=5) s3_b17_l8_k272_1137.1 s3_b17_l8_k272_1151.2 (by decide)
private theorem s3_b17_l8_k272_1153 : OddCensus 3288378683994531565958290873611636794225848221696 1139757296238716605978488803928858190939273946 ∧ GridScore 10000000 3288378683994531565958290873611636794225848221696 20456128 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1140.1 s3_b17_l8_k272_1152.2 (by decide)
private theorem s3_b17_l8_k272_1154 : OddCensus 3653754093327257295509212081790707549139831357440 1333009410590140332707457943109995789979254617 ∧ GridScore 10000000 3653754093327257295509212081790707549139831357440 20456534 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1141.1 s3_b17_l8_k272_1153.2 (by decide)
private theorem s3_b17_l8_k272_1155 : OddCensus 4019129502659983025060133289969778304053814493184 1443502411433243622076298825757389251679629861 ∧ GridScore 10000000 4019129502659983025060133289969778304053814493184 20456894 :=
  checked_bundle (m:=158) (d:=99) (J:=3) (z:=5) s3_b17_l8_k272_1139.1 s3_b17_l8_k272_1154.2 (by decide)
private theorem s3_b17_l8_k272_1156 : OddCensus 4384504911992708754611054498148849058967797628928 1461006301609010150990250023319186808010029284 ∧ GridScore 10000000 4384504911992708754611054498148849058967797628928 20457197 :=
  checked_bundle (m:=158) (d:=99) (J:=3) (z:=5) s3_b17_l8_k272_1140.1 s3_b17_l8_k272_1155.2 (by decide)
private theorem s3_b17_l8_k272_1157 : OddCensus 4749880321325434484161975706327919813881780764672 1737615130024638795241890721774444755057034577 ∧ GridScore 10000000 4749880321325434484161975706327919813881780764672 20457502 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1145.1 s3_b17_l8_k272_1156.2 (by decide)
private theorem s3_b17_l8_k272_1158 : OddCensus 5115255730658160213712896914506990568795763900416 1857760790771525295526776319843356771500643042 ∧ GridScore 10000000 5115255730658160213712896914506990568795763900416 20457782 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1145.1 s3_b17_l8_k272_1157.2 (by decide)
private theorem s3_b17_l8_k272_1159 : OddCensus 5480631139990885943263818122686061323709747036160 1946762545930087041007118481277150332795933917 ∧ GridScore 10000000 5480631139990885943263818122686061323709747036160 20458036 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1146.1 s3_b17_l8_k272_1158.2 (by decide)
private theorem s3_b17_l8_k272_1160 : OddCensus 5846006549323611672814739330865132078623730171904 2109929987479598489296815901838635964134523240 ∧ GridScore 10000000 5846006549323611672814739330865132078623730171904 20458277 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1147.1 s3_b17_l8_k272_1159.2 (by decide)
private theorem s3_b17_l8_k272_1161 : OddCensus 6576757367989063131916581747223273588451696443392 2268999169860306161765501752334333244868017386 ∧ GridScore 10000000 6576757367989063131916581747223273588451696443392 20458709 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1148.1 s3_b17_l8_k272_1160.2 (by decide)
private theorem s3_b17_l8_k272_1162 : OddCensus 7307508186654514591018424163581415098279662714880 2625533854249087421113822383795928895777944584 ∧ GridScore 10000000 7307508186654514591018424163581415098279662714880 20459109 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1149.1 s3_b17_l8_k272_1161.2 (by decide)
private theorem s3_b17_l8_k272_1163 : OddCensus 8038259005319966050120266579939556608107628986368 2778627794844661246727615495035760511511929370 ∧ GridScore 10000000 8038259005319966050120266579939556608107628986368 20459455 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1152.1 s3_b17_l8_k272_1162.2 (by decide)
private theorem s3_b17_l8_k272_1164 : OddCensus 8769009823985417509222108996297698117935595257856 2805240838899466389875518885758682439341554858 ∧ GridScore 10000000 8769009823985417509222108996297698117935595257856 20459746 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1153.1 s3_b17_l8_k272_1163.2 (by decide)
private theorem s3_b17_l8_k272_1165 : OddCensus 9499760642650868968323951412655839627763561529344 3364212007013631079597352221520906193219214956 ∧ GridScore 10000000 9499760642650868968323951412655839627763561529344 20460042 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1153.1 s3_b17_l8_k272_1164.2 (by decide)
private theorem s3_b17_l8_k272_1166 : OddCensus 10230511461316320427425793829013981137591527800832 3491632116858277282057640484572363116285763261 ∧ GridScore 10000000 10230511461316320427425793829013981137591527800832 20460305 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1153.1 s3_b17_l8_k272_1165.2 (by decide)
private theorem s3_b17_l8_k272_1167 : OddCensus 10961262279981771886527636245372122647419494072320 3808667116505467360159196554313685185080822317 ∧ GridScore 10000000 10961262279981771886527636245372122647419494072320 20460554 :=
  checked_bundle (m:=156) (d:=98) (J:=3) (z:=5) s3_b17_l8_k272_1154.1 s3_b17_l8_k272_1166.2 (by decide)
private theorem s3_b17_l8_k272_1168 : OddCensus 11692013098647223345629478661730264157247460343808 3959231615600134826835795146063923180613450652 ∧ GridScore 10000000 11692013098647223345629478661730264157247460343808 20460780 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1156.1 s3_b17_l8_k272_1167.2 (by decide)
private theorem s3_b17_l8_k272_1169 : OddCensus 13153514735978126263833163494446547176903392886784 4331596247673391565720337212183164497742950890 ∧ GridScore 10000000 13153514735978126263833163494446547176903392886784 20461192 :=
  checked_bundle (m:=158) (d:=99) (J:=3) (z:=5) s3_b17_l8_k272_1153.1 s3_b17_l8_k272_1168.2 (by decide)
private theorem s3_b17_l8_k272_1170 : OddCensus 14615016373309029182036848327162830196559325429760 5056821520597261119072947752740019814583544385 ∧ GridScore 10000000 14615016373309029182036848327162830196559325429760 20461577 :=
  checked_bundle (m:=158) (d:=99) (J:=3) (z:=5) s3_b17_l8_k272_1154.1 s3_b17_l8_k272_1169.2 (by decide)
private theorem s3_b17_l8_k272_1171 : OddCensus 16076518010639932100240533159879113216215257972736 5403804091147660601002313233010169787489547364 ∧ GridScore 10000000 16076518010639932100240533159879113216215257972736 20461914 :=
  checked_bundle (m:=160) (d:=101) (J:=3) (z:=5) s3_b17_l8_k272_1164.1 s3_b17_l8_k272_1170.2 (by decide)
private theorem s3_b17_l8_k272_1172 : OddCensus 17538019647970835018444217992595396235871190515712 5599966255181805729559561915993981741672579210 ∧ GridScore 10000000 17538019647970835018444217992595396235871190515712 20462205 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1161.1 s3_b17_l8_k272_1171.2 (by decide)
private theorem s3_b17_l8_k272_1173 : OddCensus 18999521285301737936647902825311679255527123058688 6525373557176651234854663334155904215262549993 ∧ GridScore 10000000 18999521285301737936647902825311679255527123058688 20462492 :=
  checked_bundle (m:=158) (d:=99) (J:=3) (z:=5) s3_b17_l8_k272_1157.1 s3_b17_l8_k272_1172.2 (by decide)
private theorem s3_b17_l8_k272_1174 : OddCensus 20461022922632640854851587658027962275183055601664 6789242710900961880856397588370489516783646864 ∧ GridScore 10000000 20461022922632640854851587658027962275183055601664 20462748 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1162.1 s3_b17_l8_k272_1173.2 (by decide)
private theorem s3_b17_l8_k272_1175 : OddCensus 21922524559963543773055272490744245294838988144640 7266494131654545307243532495034327510802062157 ∧ GridScore 10000000 21922524559963543773055272490744245294838988144640 20462985 :=
  checked_bundle (m:=158) (d:=99) (J:=3) (z:=5) s3_b17_l8_k272_1159.1 s3_b17_l8_k272_1174.2 (by decide)
private theorem s3_b17_l8_k272_1176 : OddCensus 23384026197294446691258957323460528314494920687616 7777300666539466268580518199989622476002826906 ∧ GridScore 10000000 23384026197294446691258957323460528314494920687616 20463207 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1164.1 s3_b17_l8_k272_1175.2 (by decide)
private theorem s3_b17_l8_k272_1177 : OddCensus 26307029471956252527666326988893094353806785773568 8360662634995880431288442467010378938426057692 ∧ GridScore 10000000 26307029471956252527666326988893094353806785773568 20463605 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1165.1 s3_b17_l8_k272_1176.2 (by decide)
private theorem s3_b17_l8_k272_1178 : OddCensus 29230032746618058364073696654325660393118650859520 9637859515818091603798801840718070054488805509 ∧ GridScore 10000000 29230032746618058364073696654325660393118650859520 20463972 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1167.1 s3_b17_l8_k272_1177.2 (by decide)
private theorem s3_b17_l8_k272_1179 : OddCensus 32153036021279864200481066319758226432430515945472 9968077026992771030927392833272337924383194334 ∧ GridScore 10000000 32153036021279864200481066319758226432430515945472 20464283 :=
  checked_bundle (m:=161) (d:=101) (J:=3) (z:=5) s3_b17_l8_k272_1164.1 s3_b17_l8_k272_1178.2 (by decide)
private theorem s3_b17_l8_k272_1180 : OddCensus 35076039295941670036888435985190792471742381031424 10527048195106935720649226169034561678260854432 ∧ GridScore 10000000 35076039295941670036888435985190792471742381031424 20464556 :=
  checked_bundle (m:=161) (d:=101) (J:=3) (z:=5) s3_b17_l8_k272_1165.1 s3_b17_l8_k272_1179.2 (by decide)
private theorem s3_b17_l8_k272_1181 : OddCensus 37999042570603475873295805650623358511054246117376 12551497462570635146609583120974228932393808489 ∧ GridScore 10000000 37999042570603475873295805650623358511054246117376 20464832 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1170.1 s3_b17_l8_k272_1180.2 (by decide)
private theorem s3_b17_l8_k272_1182 : OddCensus 40922045845265281709703175316055924550366111203328 13359848433558760565572007230630608348049378257 ∧ GridScore 10000000 40922045845265281709703175316055924550366111203328 20465084 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1170.1 s3_b17_l8_k272_1181.2 (by decide)
private theorem s3_b17_l8_k272_1183 : OddCensus 43845049119927087546110544981488490589677976289280 13731221804451409520487463642159291029500951924 ∧ GridScore 10000000 43845049119927087546110544981488490589677976289280 20465308 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1171.1 s3_b17_l8_k272_1182.2 (by decide)
private theorem s3_b17_l8_k272_1184 : OddCensus 46768052394588893382517914646921056628989841375232 14760125739815929540993227366058015107885124226 ∧ GridScore 10000000 46768052394588893382517914646921056628989841375232 20465519 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1172.1 s3_b17_l8_k272_1183.2 (by decide)
private theorem s3_b17_l8_k272_1185 : OddCensus 52614058943912505055332653977786188707613571547136 16518274813141149938236843825134849705676235465 ∧ GridScore 10000000 52614058943912505055332653977786188707613571547136 20465912 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1173.1 s3_b17_l8_k272_1184.2 (by decide)
private theorem s3_b17_l8_k272_1186 : OddCensus 58460065493236116728147393308651320786237301719040 18900488129937544321536652136584564541072457853 ∧ GridScore 10000000 58460065493236116728147393308651320786237301719040 20466272 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1175.1 s3_b17_l8_k272_1185.2 (by decide)
private theorem s3_b17_l8_k272_1187 : OddCensus 64306072042559728400962132639516452864861031890944 19564678349866718242535084233568438480717833448 ∧ GridScore 10000000 64306072042559728400962132639516452864861031890944 20466577 :=
  checked_bundle (m:=162) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1177.1 s3_b17_l8_k272_1186.2 (by decide)
private theorem s3_b17_l8_k272_1188 : OddCensus 70152078591883340073776871970381584943484762062848 20841875230688929415045443607276129596780581265 ∧ GridScore 10000000 70152078591883340073776871970381584943484762062848 20466848 :=
  checked_bundle (m:=162) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1178.1 s3_b17_l8_k272_1187.2 (by decide)
private theorem s3_b17_l8_k272_1189 : OddCensus 75998085141206951746591611301246717022108492234752 24590264154510267935439286284167789073947035846 ∧ GridScore 10000000 75998085141206951746591611301246717022108492234752 20467118 :=
  checked_bundle (m:=161) (d:=101) (J:=3) (z:=5) s3_b17_l8_k272_1174.1 s3_b17_l8_k272_1188.2 (by decide)
private theorem s3_b17_l8_k272_1190 : OddCensus 81844091690530563419406350632111849100732222406656 25173584601887806909873217363818466223406160847 ∧ GridScore 10000000 81844091690530563419406350632111849100732222406656 20467355 :=
  checked_bundle (m:=161) (d:=101) (J:=3) (z:=5) s3_b17_l8_k272_1175.1 s3_b17_l8_k272_1189.2 (by decide)
private theorem s3_b17_l8_k272_1191 : OddCensus 87690098239854175092221089962976981179355952578560 26622912453600268869897693651570580408406003454 ∧ GridScore 10000000 87690098239854175092221089962976981179355952578560 20467572 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1179.1 s3_b17_l8_k272_1190.2 (by decide)
private theorem s3_b17_l8_k272_1192 : OddCensus 93536104789177786765035829293842113257979682750464 28822976364032933870530466137904095702140373776 ∧ GridScore 10000000 93536104789177786765035829293842113257979682750464 20467778 :=
  checked_bundle (m:=159) (d:=100) (J:=3) (z:=5) s3_b17_l8_k272_1180.1 s3_b17_l8_k272_1191.2 (by decide)
private theorem s3_b17_l8_k272_1193 : OddCensus 105228117887825010110665307955572377415227143094272 31126368080098005526954423683259036509613723937 ∧ GridScore 10000000 105228117887825010110665307955572377415227143094272 20468148 :=
  checked_bundle (m:=161) (d:=101) (J:=3) (z:=5) s3_b17_l8_k272_1178.1 s3_b17_l8_k272_1192.2 (by decide)
private theorem s3_b17_l8_k272_1194 : OddCensus 116920130986472233456294786617302641572474603438080 35038003685319337274608951649570132122028932500 ∧ GridScore 10000000 116920130986472233456294786617302641572474603438080 20468481 :=
  checked_bundle (m:=161) (d:=101) (J:=3) (z:=5) s3_b17_l8_k272_1179.1 s3_b17_l8_k272_1193.2 (by decide)
private theorem s3_b17_l8_k272_1195 : OddCensus 128612144085119456801924265279032905729722063781888 38926306242882825560730127358250968790259786977 ∧ GridScore 10000000 128612144085119456801924265279032905729722063781888 20468784 :=
  checked_bundle (m:=162) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1185.1 s3_b17_l8_k272_1194.2 (by decide)
private theorem s3_b17_l8_k272_1196 : OddCensus 140304157183766680147553743940763169886969524125696 40389172678888372032765771085594771124417886871 ∧ GridScore 10000000 140304157183766680147553743940763169886969524125696 20469046 :=
  checked_bundle (m:=163) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1178.1 s3_b17_l8_k272_1195.2 (by decide)
private theorem s3_b17_l8_k272_1197 : OddCensus 151996170282413903493183222602493434044216984469504 45592611279978631450305439994442058030736755899 ∧ GridScore 10000000 151996170282413903493183222602493434044216984469504 20469296 :=
  checked_bundle (m:=161) (d:=101) (J:=3) (z:=5) s3_b17_l8_k272_1182.1 s3_b17_l8_k272_1196.2 (by decide)
private theorem s3_b17_l8_k272_1198 : OddCensus 163688183381061126838812701264223698201464444813312 48851914517866023943162048023671278452510020655 ∧ GridScore 10000000 163688183381061126838812701264223698201464444813312 20469526 :=
  checked_bundle (m:=162) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1188.1 s3_b17_l8_k272_1197.2 (by decide)
private theorem s3_b17_l8_k272_1199 : OddCensus 175380196479708350184442179925953962358711905157120 50574306680282452746252597103626292533093321606 ∧ GridScore 10000000 175380196479708350184442179925953962358711905157120 20469732 :=
  checked_bundle (m:=161) (d:=101) (J:=3) (z:=5) s3_b17_l8_k272_1184.1 s3_b17_l8_k272_1198.2 (by decide)
private theorem s3_b17_l8_k272_1200 : OddCensus 187072209578355573530071658587684226515959365500928 55913873847654325464022150536459954873405252583 ∧ GridScore 10000000 187072209578355573530071658587684226515959365500928 20469932 :=
  checked_bundle (m:=161) (d:=101) (J:=3) (z:=5) s3_b17_l8_k272_1185.1 s3_b17_l8_k272_1199.2 (by decide)
private theorem s3_b17_l8_k272_1201 : OddCensus 210456235775650020221330615911144754830454286188544 60234959598212782303637618951244759035281330722 ∧ GridScore 10000000 210456235775650020221330615911144754830454286188544 20470290 :=
  checked_bundle (m:=162) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1191.1 s3_b17_l8_k272_1200.2 (by decide)
private theorem s3_b17_l8_k272_1202 : OddCensus 233840261972944466912589573234605283144949206876160 68037031366080866209893712320857304100161588922 ∧ GridScore 10000000 233840261972944466912589573234605283144949206876160 20470614 :=
  checked_bundle (m:=162) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1192.1 s3_b17_l8_k272_1201.2 (by decide)
private theorem s3_b17_l8_k272_1203 : OddCensus 257224288170238913603848530558065811459444127563776 73393260542452860934463419977215970990892267743 ∧ GridScore 10000000 257224288170238913603848530558065811459444127563776 20470900 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1190.1 s3_b17_l8_k272_1202.2 (by decide)
private theorem s3_b17_l8_k272_1204 : OddCensus 280608314367533360295107487881526339773939048251392 74842588394165322894487896264968085175892110350 ∧ GridScore 10000000 280608314367533360295107487881526339773939048251392 20471143 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1191.1 s3_b17_l8_k272_1203.2 (by decide)
private theorem s3_b17_l8_k272_1205 : OddCensus 303992340564827806986366445204986868088433968939008 89344376959801595711340015307762236730572777879 ∧ GridScore 10000000 303992340564827806986366445204986868088433968939008 20471388 :=
  checked_bundle (m:=162) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1195.1 s3_b17_l8_k272_1204.2 (by decide)
private theorem s3_b17_l8_k272_1206 : OddCensus 327376366762122253677625402528447396402928889626624 94669856240486662959890496152950307516301578476 ∧ GridScore 10000000 327376366762122253677625402528447396402928889626624 20471611 :=
  checked_bundle (m:=161) (d:=101) (J:=3) (z:=5) s3_b17_l8_k272_1191.1 s3_b17_l8_k272_1205.2 (by decide)
private theorem s3_b17_l8_k272_1207 : OddCensus 350760392959416700368884359851907924717423810314240 96409251253242561088998979918385068835876765651 ∧ GridScore 10000000 350760392959416700368884359851907924717423810314240 20471808 :=
  checked_bundle (m:=162) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1196.1 s3_b17_l8_k272_1206.2 (by decide)
private theorem s3_b17_l8_k272_1208 : OddCensus 374144419156711147060143317175368453031918731001856 107214697711768239412161969710511385513341522557 ∧ GridScore 10000000 374144419156711147060143317175368453031918731001856 20472000 :=
  checked_bundle (m:=162) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1197.1 s3_b17_l8_k272_1207.2 (by decide)
private theorem s3_b17_l8_k272_1209 : OddCensus 420912471551300040442661231822289509660908572377088 117798400969507479613732447702974649786843976142 ∧ GridScore 10000000 420912471551300040442661231822289509660908572377088 20472350 :=
  checked_bundle (m:=162) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1199.1 s3_b17_l8_k272_1208.2 (by decide)
private theorem s3_b17_l8_k272_1210 : OddCensus 467680523945888933825179146469210566289898413752320 134178410469550751428991155141411771724616094923 ∧ GridScore 10000000 467680523945888933825179146469210566289898413752320 20472669 :=
  checked_bundle (m:=162) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1200.1 s3_b17_l8_k272_1209.2 (by decide)
private theorem s3_b17_l8_k272_1211 : OddCensus 514448576340477827207697061116131622918888255127552 143406017177518139453896918048519514882013273054 ∧ GridScore 10000000 514448576340477827207697061116131622918888255127552 20472948 :=
  checked_bundle (m:=165) (d:=104) (J:=3) (z:=5) s3_b17_l8_k272_1202.1 s3_b17_l8_k272_1210.2 (by decide)
private theorem s3_b17_l8_k272_1212 : OddCensus 561216628735066720590214975763052679547878096502784 147013658561412560795433002330421302068065535398 ∧ GridScore 10000000 561216628735066720590214975763052679547878096502784 20473187 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1199.1 s3_b17_l8_k272_1211.2 (by decide)
private theorem s3_b17_l8_k272_1213 : OddCensus 607984681129655613972732890409973736176867937878016 174065828594090962521925708115283906926686661595 ∧ GridScore 10000000 607984681129655613972732890409973736176867937878016 20473426 :=
  checked_bundle (m:=162) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1203.1 s3_b17_l8_k272_1212.2 (by decide)
private theorem s3_b17_l8_k272_1214 : OddCensus 654752733524244507355250805056894792805857779253248 180784149449625417365113125484738520953996597962 ∧ GridScore 10000000 654752733524244507355250805056894792805857779253248 20473639 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1201.1 s3_b17_l8_k272_1213.2 (by decide)
private theorem s3_b17_l8_k272_1215 : OddCensus 701520785918833400737768719703815849434847620628480 186882745542873701006954313930548680598809867910 ∧ GridScore 10000000 701520785918833400737768719703815849434847620628480 20473830 :=
  checked_bundle (m:=162) (d:=102) (J:=3) (z:=5) s3_b17_l8_k272_1204.1 s3_b17_l8_k272_1214.2 (by decide)
private theorem s3_b17_l8_k272_1216 : OddCensus 748288838313422294120286634350736906063837462003712 209462729970398470955003788509878385008654291849 ∧ GridScore 10000000 748288838313422294120286634350736906063837462003712 20474017 :=
  checked_bundle (m:=165) (d:=104) (J:=3) (z:=5) s3_b17_l8_k272_1207.1 s3_b17_l8_k272_1215.2 (by decide)
private theorem s3_b17_l8_k272_1217 : OddCensus 841824943102600080885322463644579019321817144754176 218052288364148023008234027817408485293350588431 ∧ GridScore 10000000 841824943102600080885322463644579019321817144754176 20474341 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1203.1 s3_b17_l8_k272_1216.2 (by decide)
private theorem s3_b17_l8_k272_1218 : OddCensus 935361047891777867650358292938421132579796827504640 243611454186143011980553605411859351862093484486 ∧ GridScore 10000000 935361047891777867650358292938421132579796827504640 20474631 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1204.1 s3_b17_l8_k272_1217.2 (by decide)
private theorem s3_b17_l8_k272_1219 : OddCensus 1028897152680955654415394122232263245837776510255104 275201063686263564006843948049580243675858886068 ∧ GridScore 10000000 1028897152680955654415394122232263245837776510255104 20474899 :=
  checked_bundle (m:=166) (d:=104) (J:=3) (z:=5) s3_b17_l8_k272_1202.1 s3_b17_l8_k272_1218.2 (by decide)
private theorem s3_b17_l8_k272_1220 : OddCensus 1122433257470133441180429951526105359095756193005568 280557292862635558731413655705938910566589564889 ∧ GridScore 10000000 1122433257470133441180429951526105359095756193005568 20475127 :=
  checked_bundle (m:=166) (d:=104) (J:=3) (z:=5) s3_b17_l8_k272_1203.1 s3_b17_l8_k272_1219.2 (by decide)
private theorem s3_b17_l8_k272_1221 : OddCensus 1215969362259311227945465780819947472353735875756032 324203239444310982522817881470800156967029003589 ∧ GridScore 10000000 1215969362259311227945465780819947472353735875756032 20475350 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1208.1 s3_b17_l8_k272_1220.2 (by decide)
private theorem s3_b17_l8_k272_1222 : OddCensus 1309505467048489014710501610113789585611715558506496 358185037380478886079663438069485448408714716962 ∧ GridScore 10000000 1309505467048489014710501610113789585611715558506496 20475561 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1209.1 s3_b17_l8_k272_1221.2 (by decide)
private theorem s3_b17_l8_k272_1223 : OddCensus 1403041571837666801475537439407631698869695241256960 358896780672332749736683460769962173624274510622 ∧ GridScore 10000000 1403041571837666801475537439407631698869695241256960 20475744 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1209.1 s3_b17_l8_k272_1222.2 (by decide)
private theorem s3_b17_l8_k272_1224 : OddCensus 1496577676626844588240573268701473812127674924007424 399386628142658548564237269515098047945789682851 ∧ GridScore 10000000 1496577676626844588240573268701473812127674924007424 20475922 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1210.1 s3_b17_l8_k272_1223.2 (by decide)
private theorem s3_b17_l8_k272_1225 : OddCensus 1683649886205200161770644927289158038643634289508352 432724072820908463601438133728904543486929914430 ∧ GridScore 10000000 1683649886205200161770644927289158038643634289508352 20476244 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1211.1 s3_b17_l8_k272_1224.2 (by decide)
private theorem s3_b17_l8_k272_1226 : OddCensus 1870722095783555735300716585876842265159593655009280 481843738704178479362245247864226223029831482893 ∧ GridScore 10000000 1870722095783555735300716585876842265159593655009280 20476531 :=
  checked_bundle (m:=165) (d:=104) (J:=3) (z:=5) s3_b17_l8_k272_1217.1 s3_b17_l8_k272_1225.2 (by decide)
private theorem s3_b17_l8_k272_1227 : OddCensus 2057794305361911308830788244464526491675553020510208 511476328999950290516798365530946357984535863824 ∧ GridScore 10000000 2057794305361911308830788244464526491675553020510208 20476780 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1215.1 s3_b17_l8_k272_1226.2 (by decide)
private theorem s3_b17_l8_k272_1228 : OddCensus 2244866514940266882360859903052210718191512386011136 542645871821224612518078079417806162679076584345 ∧ GridScore 10000000 2244866514940266882360859903052210718191512386011136 20477000 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1217.1 s3_b17_l8_k272_1227.2 (by decide)
private theorem s3_b17_l8_k272_1229 : OddCensus 2431938724518622455890931561639894944707471751512064 619717729014103288329428081480418859084922143483 ∧ GridScore 10000000 2431938724518622455890931561639894944707471751512064 20477213 :=
  checked_bundle (m:=165) (d:=104) (J:=3) (z:=5) s3_b17_l8_k272_1220.1 s3_b17_l8_k272_1228.2 (by decide)
private theorem s3_b17_l8_k272_1230 : OddCensus 2619010934096978029421003220227579171223431117012992 676139209799516036241840952644684780584468603943 ∧ GridScore 10000000 2619010934096978029421003220227579171223431117012992 20477412 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1217.1 s3_b17_l8_k272_1229.2 (by decide)
private theorem s3_b17_l8_k272_1231 : OddCensus 2806083143675333602951074878815263397739390482513920 700249047769798563254136053951383532968211657391 ∧ GridScore 10000000 2806083143675333602951074878815263397739390482513920 20477591 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1217.1 s3_b17_l8_k272_1230.2 (by decide)
private theorem s3_b17_l8_k272_1232 : OddCensus 2993155353253689176481146537402947624255349848014848 762091438871878448271610025450176759754447879939 ∧ GridScore 10000000 2993155353253689176481146537402947624255349848014848 20477761 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1219.1 s3_b17_l8_k272_1231.2 (by decide)
private theorem s3_b17_l8_k272_1233 : OddCensus 3367299772410400323541289854578316077287268579016704 839544385324696116399084735003577304020442479869 ∧ GridScore 10000000 3367299772410400323541289854578316077287268579016704 20478073 :=
  checked_bundle (m:=166) (d:=104) (J:=3) (z:=5) s3_b17_l8_k272_1217.1 s3_b17_l8_k272_1232.2 (by decide)
private theorem s3_b17_l8_k272_1234 : OddCensus 3741444191567111470601433171753684530319187310018560 931522918060263788063381390986805224927652007985 ∧ GridScore 10000000 3741444191567111470601433171753684530319187310018560 20478350 :=
  checked_bundle (m:=164) (d:=103) (J:=3) (z:=5) s3_b17_l8_k272_1220.1 s3_b17_l8_k272_1233.2 (by decide)
private theorem s3_b17_l8_k272_1235 : OddCensus 4115588610723822617661576488929052983351106041020416 1008083947586485928756371563970757528395726502450 ∧ GridScore 10000000 4115588610723822617661576488929052983351106041020416 20478595 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1223.1 s3_b17_l8_k272_1234.2 (by decide)
private theorem s3_b17_l8_k272_1236 : OddCensus 4489733029880533764721719806104421436383024772022272 1081911239735061642621126236929699898258381906258 ∧ GridScore 10000000 4489733029880533764721719806104421436383024772022272 20478815 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1225.1 s3_b17_l8_k272_1235.2 (by decide)
private theorem s3_b17_l8_k272_1237 : OddCensus 4863877449037244911781863123279789889414943503024128 1212795438303457698817689716485192138657227402046 ∧ GridScore 10000000 4863877449037244911781863123279789889414943503024128 20479023 :=
  checked_bundle (m:=166) (d:=104) (J:=3) (z:=5) s3_b17_l8_k272_1220.1 s3_b17_l8_k272_1236.2 (by decide)
private theorem s3_b17_l8_k272_1238 : OddCensus 5238021868193956058842006440455158342446862234025984 1293327697346869953136855376865220416494146472678 ∧ GridScore 10000000 5238021868193956058842006440455158342446862234025984 20479213 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1226.1 s3_b17_l8_k272_1237.2 (by decide)
private theorem s3_b17_l8_k272_1239 : OddCensus 5612166287350667205902149757630526795478780965027840 1394005198981392375064414616713100146287201202692 ∧ GridScore 10000000 5612166287350667205902149757630526795478780965027840 20479391 :=
  checked_bundle (m:=166) (d:=104) (J:=3) (z:=5) s3_b17_l8_k272_1222.1 s3_b17_l8_k272_1238.2 (by decide)
private theorem s3_b17_l8_k272_1240 : OddCensus 5986310706507378352962293074805895248510699696029696 1480480902848221823419066861370456544053358387966 ∧ GridScore 10000000 5986310706507378352962293074805895248510699696029696 20479556 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1227.1 s3_b17_l8_k272_1239.2 (by decide)
private theorem s3_b17_l8_k272_1241 : OddCensus 6734599544820800647082579709156632154574537158033408 1593498479385333056858960236281611891242100131225 ∧ GridScore 10000000 6734599544820800647082579709156632154574537158033408 20479852 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1229.1 s3_b17_l8_k272_1240.2 (by decide)
private theorem s3_b17_l8_k272_1242 : OddCensus 7482888383134222941202866343507369060638374620037120 1812216751899284099526295133246076651434509589642 ∧ GridScore 10000000 7482888383134222941202866343507369060638374620037120 20480122 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1230.1 s3_b17_l8_k272_1241.2 (by decide)
private theorem s3_b17_l8_k272_1243 : OddCensus 8231177221447645235323152977858105966702212082040832 1938153572375208382414961955739188088932384914089 ∧ GridScore 10000000 8231177221447645235323152977858105966702212082040832 20480358 :=
  checked_bundle (m:=169) (d:=106) (J:=3) (z:=5) s3_b17_l8_k272_1228.1 s3_b17_l8_k272_1242.2 (by decide)
private theorem s3_b17_l8_k272_1244 : OddCensus 8979466059761067529443439612208842872766049544044544 2015225429568087058226311957801800785338230473227 ∧ GridScore 10000000 8979466059761067529443439612208842872766049544044544 20480563 :=
  checked_bundle (m:=169) (d:=106) (J:=3) (z:=5) s3_b17_l8_k272_1229.1 s3_b17_l8_k272_1243.2 (by decide)
private theorem s3_b17_l8_k272_1245 : OddCensus 9727754898074489823563726246559579778829887006048256 2300215510881540769193382967205366852256209461482 ∧ GridScore 10000000 9727754898074489823563726246559579778829887006048256 20480761 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1233.1 s3_b17_l8_k272_1244.2 (by decide)
private theorem s3_b17_l8_k272_1246 : OddCensus 10476043736387912117684012880910316684893724468051968 2549714658822688499985337990027110765767926523955 ∧ GridScore 10000000 10476043736387912117684012880910316684893724468051968 20480949 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1234.1 s3_b17_l8_k272_1245.2 (by decide)
private theorem s3_b17_l8_k272_1247 : OddCensus 11224332574701334411804299515261053590957561930055680 2631051864871868876305591821972745915324356482020 ∧ GridScore 10000000 11224332574701334411804299515261053590957561930055680 20481117 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1235.1 s3_b17_l8_k272_1246.2 (by decide)
private theorem s3_b17_l8_k272_1248 : OddCensus 11972621413014756705924586149611790497021399392059392 2793348656600407171060513847772944754017219479977 ∧ GridScore 10000000 11972621413014756705924586149611790497021399392059392 20481273 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1235.1 s3_b17_l8_k272_1247.2 (by decide)
private theorem s3_b17_l8_k272_1249 : OddCensus 13469199089641601294165159418313264309149074316066816 3160356939045917235876754026087578202971583377530 ∧ GridScore 10000000 13469199089641601294165159418313264309149074316066816 20481567 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1237.1 s3_b17_l8_k272_1248.2 (by decide)
private theorem s3_b17_l8_k272_1250 : OddCensus 14965776766268445882405732687014738121276749240074240 3560706605023447844078500079106321312105872980476 ∧ GridScore 10000000 14965776766268445882405732687014738121276749240074240 20481832 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1238.1 s3_b17_l8_k272_1249.2 (by decide)
private theorem s3_b17_l8_k272_1251 : OddCensus 16462354442895290470646305955716211933404424164081664 3778411550855939144634537128878662930283107488103 ∧ GridScore 10000000 16462354442895290470646305955716211933404424164081664 20482062 :=
  checked_bundle (m:=170) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1241.1 s3_b17_l8_k272_1250.2 (by decide)
private theorem s3_b17_l8_k272_1252 : OddCensus 17958932119522135058886879224417685745532099088089088 3997129823369890187301872025843127690475516946520 ∧ GridScore 10000000 17958932119522135058886879224417685745532099088089088 20482265 :=
  checked_bundle (m:=170) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1242.1 s3_b17_l8_k272_1251.2 (by decide)
private theorem s3_b17_l8_k272_1253 : OddCensus 19455509796148979647127452493119159557659774012096512 4510064553976064126820293041723508141625278630851 ∧ GridScore 10000000 19455509796148979647127452493119159557659774012096512 20482459 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1241.1 s3_b17_l8_k272_1252.2 (by decide)
private theorem s3_b17_l8_k272_1254 : OddCensus 20952087472775824235368025761820633369787448936103936 4882774450366351799806624307516554961920472027052 ∧ GridScore 10000000 20952087472775824235368025761820633369787448936103936 20482639 :=
  checked_bundle (m:=169) (d:=106) (J:=3) (z:=5) s3_b17_l8_k272_1239.1 s3_b17_l8_k272_1253.2 (by decide)
private theorem s3_b17_l8_k272_1255 : OddCensus 22448665149402668823608599030522107181915123860111360 5184089406945974277513402471743164862789644873229 ∧ GridScore 10000000 22448665149402668823608599030522107181915123860111360 20482804 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1243.1 s3_b17_l8_k272_1254.2 (by decide)
private theorem s3_b17_l8_k272_1256 : OddCensus 23945242826029513411849172299223580994042798784118784 5503906813880092631395982864381879694087015405543 ∧ GridScore 10000000 23945242826029513411849172299223580994042798784118784 20482958 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1243.1 s3_b17_l8_k272_1255.2 (by decide)
private theorem s3_b17_l8_k272_1257 : OddCensus 26938398179283202588330318836626528618298148632133632 5998739853561235409216946762210222430194434578874 ∧ GridScore 10000000 26938398179283202588330318836626528618298148632133632 20483237 :=
  checked_bundle (m:=169) (d:=106) (J:=3) (z:=5) s3_b17_l8_k272_1242.1 s3_b17_l8_k272_1256.2 (by decide)
private theorem s3_b17_l8_k272_1258 : OddCensus 29931553532536891764811465374029476242553498480148480 6822430524314151577054055522864024830818964068193 ∧ GridScore 10000000 29931553532536891764811465374029476242553498480148480 20483491 :=
  checked_bundle (m:=169) (d:=106) (J:=3) (z:=5) s3_b17_l8_k272_1243.1 s3_b17_l8_k272_1257.2 (by decide)
private theorem s3_b17_l8_k272_1259 : OddCensus 32924708885790580941292611911432423866808848328163328 7495179440205059483325988937017028230021890957130 ∧ GridScore 10000000 32924708885790580941292611911432423866808848328163328 20483719 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1247.1 s3_b17_l8_k272_1258.2 (by decide)
private theorem s3_b17_l8_k272_1260 : OddCensus 35917864239044270117773758448835371491064198176178176 7801802676675680601202878051164509111381603362180 ∧ GridScore 10000000 35917864239044270117773758448835371491064198176178176 20483917 :=
  checked_bundle (m:=171) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1242.1 s3_b17_l8_k272_1259.2 (by decide)
private theorem s3_b17_l8_k272_1261 : OddCensus 38911019592297959294254904986238319115319548024193024 8829499311315615464521315433473329433907814007803 ∧ GridScore 10000000 38911019592297959294254904986238319115319548024193024 20484107 :=
  checked_bundle (m:=169) (d:=106) (J:=3) (z:=5) s3_b17_l8_k272_1246.1 s3_b17_l8_k272_1260.2 (by decide)
private theorem s3_b17_l8_k272_1262 : OddCensus 41904174945551648470736051523641266739574897872207872 9240694229532454364073479360371290527885625880298 ∧ GridScore 10000000 41904174945551648470736051523641266739574897872207872 20484277 :=
  checked_bundle (m:=170) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1251.1 s3_b17_l8_k272_1261.2 (by decide)
private theorem s3_b17_l8_k272_1263 : OddCensus 44897330298805337647217198061044214363830247720222720 9770887159370326020544933229379854385283761128697 ∧ GridScore 10000000 44897330298805337647217198061044214363830247720222720 20484433 :=
  checked_bundle (m:=169) (d:=106) (J:=3) (z:=5) s3_b17_l8_k272_1248.1 s3_b17_l8_k272_1262.2 (by decide)
private theorem s3_b17_l8_k272_1264 : OddCensus 47890485652059026823698344598447161988085597568237568 10757173595183085819096184238287212994076216400254 ∧ GridScore 10000000 47890485652059026823698344598447161988085597568237568 20484583 :=
  checked_bundle (m:=167) (d:=105) (J:=3) (z:=5) s3_b17_l8_k272_1251.1 s3_b17_l8_k272_1263.2 (by decide)
private theorem s3_b17_l8_k272_1265 : OddCensus 53876796358566405176660637673253057236596297264267264 11437513664778170063133354985307708079043494097686 ∧ GridScore 10000000 53876796358566405176660637673253057236596297264267264 20484849 :=
  checked_bundle (m:=170) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1254.1 s3_b17_l8_k272_1264.2 (by decide)
private theorem s3_b17_l8_k272_1266 : OddCensus 59863107065073783529622930748058952485106996960296960 13151102564027213938610501988471558330730541154616 ∧ GridScore 10000000 59863107065073783529622930748058952485106996960296960 20485094 :=
  checked_bundle (m:=170) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1256.1 s3_b17_l8_k272_1265.2 (by decide)
private theorem s3_b17_l8_k272_1267 : OddCensus 65849417771581161882585223822864847733617696656326656 13909892762039042407735248697166065605053683952301 ∧ GridScore 10000000 65849417771581161882585223822864847733617696656326656 20485306 :=
  checked_bundle (m:=172) (d:=108) (J:=3) (z:=5) s3_b17_l8_k272_1253.1 s3_b17_l8_k272_1266.2 (by decide)
private theorem s3_b17_l8_k272_1268 : OddCensus 71835728478088540235547516897670742982128396352356352 14282602658429330080721579962959112425348877348502 ∧ GridScore 10000000 71835728478088540235547516897670742982128396352356352 20485487 :=
  checked_bundle (m:=172) (d:=108) (J:=3) (z:=5) s3_b17_l8_k272_1254.1 s3_b17_l8_k272_1267.2 (by decide)
private theorem s3_b17_l8_k272_1269 : OddCensus 77822039184595918588509809972476638230639096048386048 16654539345931878972044151539550754506503497174144 ∧ GridScore 10000000 77822039184595918588509809972476638230639096048386048 20485666 :=
  checked_bundle (m:=170) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1258.1 s3_b17_l8_k272_1268.2 (by decide)
private theorem s3_b17_l8_k272_1270 : OddCensus 83808349891103296941472103047282533479149795744415744 18387692470588763762540580275463672747473462703020 ∧ GridScore 10000000 83808349891103296941472103047282533479149795744415744 20485835 :=
  checked_bundle (m:=170) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1259.1 s3_b17_l8_k272_1269.2 (by decide)
private theorem s3_b17_l8_k272_1271 : OddCensus 89794660597610675294434396122088428727660495440445440 18726368034028711040080762514149764306586640146570 ∧ GridScore 10000000 89794660597610675294434396122088428727660495440445440 20485984 :=
  checked_bundle (m:=170) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1260.1 s3_b17_l8_k272_1270.2 (by decide)
private theorem s3_b17_l8_k272_1272 : OddCensus 95780971304118053647396689196894323976171195136475136 20846521204403948947286988342757110148633354470632 ∧ GridScore 10000000 95780971304118053647396689196894323976171195136475136 20486130 :=
  checked_bundle (m:=170) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1261.1 s3_b17_l8_k272_1271.2 (by decide)
private theorem s3_b17_l8_k272_1273 : OddCensus 107753592717132810353321275346506114473192594528534528 22350172658356090890726940715953596762131670021566 ∧ GridScore 10000000 107753592717132810353321275346506114473192594528534528 20486390 :=
  checked_bundle (m:=170) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1262.1 s3_b17_l8_k272_1272.2 (by decide)
private theorem s3_b17_l8_k272_1274 : OddCensus 119726214130147567059245861496117904970213993920593920 26019512768508002273861929361927959589609802859900 ∧ GridScore 10000000 119726214130147567059245861496117904970213993920593920 20486632 :=
  checked_bundle (m:=170) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1264.1 s3_b17_l8_k272_1273.2 (by decide)
private theorem s3_b17_l8_k272_1275 : OddCensus 131698835543162323765170447645729695467235393312653312 27629155727441572026351226744358444360764624650703 ∧ GridScore 10000000 131698835543162323765170447645729695467235393312653312 20486842 :=
  checked_bundle (m:=172) (d:=108) (J:=3) (z:=5) s3_b17_l8_k272_1261.1 s3_b17_l8_k272_1274.2 (by decide)
private theorem s3_b17_l8_k272_1276 : OddCensus 143671456956177080471095033795341485964256792704712704 28040350645658410925903390671256405454742436523198 ∧ GridScore 10000000 143671456956177080471095033795341485964256792704712704 20487020 :=
  checked_bundle (m:=172) (d:=108) (J:=3) (z:=5) s3_b17_l8_k272_1262.1 s3_b17_l8_k272_1275.2 (by decide)
private theorem s3_b17_l8_k272_1277 : OddCensus 155644078369191837177019619944953276461278192096772096 32783267880293342568927400897306407004346142328018 ∧ GridScore 10000000 155644078369191837177019619944953276461278192096772096 20487196 :=
  checked_bundle (m:=170) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1266.1 s3_b17_l8_k272_1276.2 (by decide)
private theorem s3_b17_l8_k272_1278 : OddCensus 167616699782206593882944206094565066958299591488831488 34256744115340531521383573376893606652647229703879 ∧ GridScore 10000000 167616699782206593882944206094565066958299591488831488 20487354 :=
  checked_bundle (m:=172) (d:=108) (J:=3) (z:=5) s3_b17_l8_k272_1264.1 s3_b17_l8_k272_1277.2 (by decide)
private theorem s3_b17_l8_k272_1279 : OddCensus 179589321195221350588868792244176857455320990880890880 36131733373135390958477348888929622815758950917282 ∧ GridScore 10000000 179589321195221350588868792244176857455320990880890880 20487498 :=
  checked_bundle (m:=170) (d:=107) (J:=3) (z:=5) s3_b17_l8_k272_1268.1 s3_b17_l8_k272_1278.2 (by decide)
private theorem s3_b17_l8_k272_1280 : OddCensus 191561942608236107294793378393788647952342390272950272 40447426930638382239286864457584451971992761406791 ∧ GridScore 10000000 191561942608236107294793378393788647952342390272950272 20487639 :=
  checked_bundle (m:=173) (d:=109) (J:=3) (z:=5) s3_b17_l8_k272_1270.1 s3_b17_l8_k272_1279.2 (by decide)
private theorem s3_b17_l8_k272_1281 : OddCensus 215507185434265620706642550693012228946385189057069056 42109377386227977250480115663493737995338899916651 ∧ GridScore 10000000 215507185434265620706642550693012228946385189057069056 20487884 :=
  checked_bundle (m:=172) (d:=108) (J:=3) (z:=5) s3_b17_l8_k272_1267.1 s3_b17_l8_k272_1280.2 (by decide)
private theorem s3_b17_l8_k272_1282 : OddCensus 239452428260295134118491722992235809940427987841187840 47182001386649754063923924757008063547348295973577 ∧ GridScore 10000000 239452428260295134118491722992235809940427987841187840 20488103 :=
  checked_bundle (m:=172) (d:=108) (J:=3) (z:=5) s3_b17_l8_k272_1268.1 s3_b17_l8_k272_1281.2 (by decide)
private theorem s3_b17_l8_k272_1283 : OddCensus 263397671086324647530340895291459390934470786625306624 53523344567695674576513244031552785523278579830590 ∧ GridScore 10000000 263397671086324647530340895291459390934470786625306624 20488307 :=
  checked_bundle (m:=174) (d:=109) (J:=3) (z:=5) s3_b17_l8_k272_1266.1 s3_b17_l8_k272_1282.2 (by decide)
private theorem s3_b17_l8_k272_1284 : OddCensus 287342913912354160942190067590682971928513585409425408 54282134765707503045637990740247292797601722628275 ∧ GridScore 10000000 287342913912354160942190067590682971928513585409425408 20488479 :=
  checked_bundle (m:=174) (d:=109) (J:=3) (z:=5) s3_b17_l8_k272_1267.1 s3_b17_l8_k272_1283.2 (by decide)
private theorem s3_b17_l8_k272_1285 : OddCensus 311288156738383674354039239889906552922556384193544192 61025594970312113304198062963641272892014464093095 ∧ GridScore 10000000 311288156738383674354039239889906552922556384193544192 20488643 :=
  checked_bundle (m:=172) (d:=108) (J:=3) (z:=5) s3_b17_l8_k272_1271.1 s3_b17_l8_k272_1284.2 (by decide)
private theorem s3_b17_l8_k272_1286 : OddCensus 335233399564413187765888412189130133916599182977662976 64806574745741108387147197641457704162274601029483 ∧ GridScore 10000000 335233399564413187765888412189130133916599182977662976 20488792 :=
  checked_bundle (m:=173) (d:=109) (J:=3) (z:=5) s3_b17_l8_k272_1276.1 s3_b17_l8_k272_1285.2 (by decide)
private theorem s3_b17_l8_k272_1287 : OddCensus 359178642390442701177737584488353714910641981761781760 69349313698670982295301718993166384079273696628816 ∧ GridScore 10000000 359178642390442701177737584488353714910641981761781760 20488930 :=
  checked_bundle (m:=172) (d:=108) (J:=3) (z:=5) s3_b17_l8_k272_1273.1 s3_b17_l8_k272_1286.2 (by decide)
private theorem s3_b17_l8_k272_1288 : OddCensus 383123885216472214589586756787577295904684780545900544 77718567912854382818894185466862025638466032127875 ∧ GridScore 10000000 383123885216472214589586756787577295904684780545900544 20489066 :=
  checked_bundle (m:=172) (d:=108) (J:=3) (z:=5) s3_b17_l8_k272_1274.1 s3_b17_l8_k272_1287.2 (by decide)
private theorem s3_b17_l8_k272_1289 : OddCensus 431014370868531241413285101386024457892770378114138112 84028124975819441711840960677013789141335056579403 ∧ GridScore 10000000 431014370868531241413285101386024457892770378114138112 20489310 :=
  checked_bundle (m:=172) (d:=108) (J:=3) (z:=5) s3_b17_l8_k272_1275.1 s3_b17_l8_k272_1288.2 (by decide)
private theorem s3_b17_l8_k272_1290 : OddCensus 478904856520590268236983445984471619880855975682375680 93582091126343753696221445421775556185883930225450 ∧ GridScore 10000000 478904856520590268236983445984471619880855975682375680 20489528 :=
  checked_bundle (m:=173) (d:=109) (J:=3) (z:=5) s3_b17_l8_k272_1281.1 s3_b17_l8_k272_1289.2 (by decide)
private theorem s3_b17_l8_k272_1291 : OddCensus 526795342172649295060681790582918781868941573250613248 97567835439133835046176447733431416065608671397171 ∧ GridScore 10000000 526795342172649295060681790582918781868941573250613248 20489714 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1278.1 s3_b17_l8_k272_1290.2 (by decide)
private theorem s3_b17_l8_k272_1292 : OddCensus 574685827824708321884380135181365943857027170818850816 103758518254431685764079738814122261384954203100083 ∧ GridScore 10000000 574685827824708321884380135181365943857027170818850816 20489879 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1280.1 s3_b17_l8_k272_1291.2 (by decide)
private theorem s3_b17_l8_k272_1293 : OddCensus 622576313476767348708078479779813105845112768387088384 120461338145856358475876843286609630471159618739588 ∧ GridScore 10000000 622576313476767348708078479779813105845112768387088384 20490041 :=
  checked_bundle (m:=173) (d:=109) (J:=3) (z:=5) s3_b17_l8_k272_1284.1 s3_b17_l8_k272_1292.2 (by decide)
private theorem s3_b17_l8_k272_1294 : OddCensus 670466799128826375531776824378260267833198365955325952 127599472794277226927688526064615786181981566439405 ∧ GridScore 10000000 670466799128826375531776824378260267833198365955325952 20490188 :=
  checked_bundle (m:=173) (d:=109) (J:=3) (z:=5) s3_b17_l8_k272_1284.1 s3_b17_l8_k272_1293.2 (by decide)
private theorem s3_b17_l8_k272_1295 : OddCensus 718357284780885402355475168976707429821283963523563520 134558043170477508226685676904043870307078793105665 ∧ GridScore 10000000 718357284780885402355475168976707429821283963523563520 20490322 :=
  checked_bundle (m:=173) (d:=109) (J:=3) (z:=5) s3_b17_l8_k272_1285.1 s3_b17_l8_k272_1294.2 (by decide)
private theorem s3_b17_l8_k272_1296 : OddCensus 766247770432944429179173513575154591809369561091801088 145692267765923042801883572975900561318845362943310 ∧ GridScore 10000000 766247770432944429179173513575154591809369561091801088 20490449 :=
  checked_bundle (m:=173) (d:=109) (J:=3) (z:=5) s3_b17_l8_k272_1286.1 s3_b17_l8_k272_1295.2 (by decide)
private theorem s3_b17_l8_k272_1297 : OddCensus 862028741737062482826570202772048915785540756228276224 161564152941643764152995090586828133549636877434713 ∧ GridScore 10000000 862028741737062482826570202772048915785540756228276224 20490684 :=
  checked_bundle (m:=174) (d:=109) (J:=3) (z:=5) s3_b17_l8_k272_1280.1 s3_b17_l8_k272_1296.2 (by decide)
private theorem s3_b17_l8_k272_1298 : OddCensus 957809713041180536473966891968943239761711951364751360 181179815574557709837989892088721818553885194467850 ∧ GridScore 10000000 957809713041180536473966891968943239761711951364751360 20490895 :=
  checked_bundle (m:=172) (d:=108) (J:=3) (z:=5) s3_b17_l8_k272_1284.1 s3_b17_l8_k272_1297.2 (by decide)
private theorem s3_b17_l8_k272_1299 : OddCensus 1053590684345298590121363581165837563737883146501226496 191428757393327715436732946354533322988197484416067 ∧ GridScore 10000000 1053590684345298590121363581165837563737883146501226496 20491077 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1286.1 s3_b17_l8_k272_1298.2 (by decide)
private theorem s3_b17_l8_k272_1300 : OddCensus 1149371655649416643768760270362731887714054341637701632 202742832911539610558858890779075106692536565519159 ∧ GridScore 10000000 1149371655649416643768760270362731887714054341637701632 20491238 :=
  checked_bundle (m:=176) (d:=111) (J:=3) (z:=5) s3_b17_l8_k272_1292.1 s3_b17_l8_k272_1299.2 (by decide)
private theorem s3_b17_l8_k272_1301 : OddCensus 1245152626953534697416156959559626211690225536774176768 233846307339773102211313442963411139689270789754191 ∧ GridScore 10000000 1245152626953534697416156959559626211690225536774176768 20491395 :=
  checked_bundle (m:=172) (d:=108) (J:=3) (z:=5) s3_b17_l8_k272_1287.1 s3_b17_l8_k272_1300.2 (by decide)
private theorem s3_b17_l8_k272_1302 : OddCensus 1340933598257652751063553648756520535666396731910651904 242305853285302700523823146568358312673738660812633 ∧ GridScore 10000000 1340933598257652751063553648756520535666396731910651904 20491534 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1289.1 s3_b17_l8_k272_1301.2 (by decide)
private theorem s3_b17_l8_k272_1303 : OddCensus 1436714569561770804710950337953414859642567927047127040 262886804988654416493711773179047408854754657472965 ∧ GridScore 10000000 1436714569561770804710950337953414859642567927047127040 20491665 :=
  checked_bundle (m:=174) (d:=109) (J:=3) (z:=5) s3_b17_l8_k272_1285.1 s3_b17_l8_k272_1302.2 (by decide)
private theorem s3_b17_l8_k272_1304 : OddCensus 1532495540865888858358347027150309183618739122183602176 286565498950357356750378179793157054328642077377647 ∧ GridScore 10000000 1532495540865888858358347027150309183618739122183602176 20491790 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1291.1 s3_b17_l8_k272_1303.2 (by decide)
private theorem s3_b17_l8_k272_1305 : OddCensus 1724057483474124965653140405544097831571081512456552448 293691792225811596338458361883735689623838528179959 ∧ GridScore 10000000 1724057483474124965653140405544097831571081512456552448 20492003 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1292.1 s3_b17_l8_k272_1304.2 (by decide)
private theorem s3_b17_l8_k272_1306 : OddCensus 1915619426082361072947933783937886479523423902729502720 342050157779132920812651903534491963416524664666110 ∧ GridScore 10000000 1915619426082361072947933783937886479523423902729502720 20492202 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1293.1 s3_b17_l8_k272_1305.2 (by decide)
private theorem s3_b17_l8_k272_1307 : OddCensus 2107181368690597180242727162331675127475766293002452992 369670476366426629214746550291272129647020139300223 ∧ GridScore 10000000 2107181368690597180242727162331675127475766293002452992 20492378 :=
  checked_bundle (m:=177) (d:=111) (J:=3) (z:=5) s3_b17_l8_k272_1291.1 s3_b17_l8_k272_1306.2 (by decide)
private theorem s3_b17_l8_k272_1308 : OddCensus 2298743311298833287537520540725463775428108683275403264 375861159181724479932649841371962974966365671003135 ∧ GridScore 10000000 2298743311298833287537520540725463775428108683275403264 20492527 :=
  checked_bundle (m:=177) (d:=111) (J:=3) (z:=5) s3_b17_l8_k272_1292.1 s3_b17_l8_k272_1307.2 (by decide)
private theorem s3_b17_l8_k272_1309 : OddCensus 2490305253907069394832313919119252423380451073548353536 446464063898713630014563025191248275907963365054527 ∧ GridScore 10000000 2490305253907069394832313919119252423380451073548353536 20492677 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1297.1 s3_b17_l8_k272_1308.2 (by decide)
private theorem s3_b17_l8_k272_1310 : OddCensus 2681867196515305502127107297513041071332793463821303808 477183999100453892906782571359629390638593166801773 ∧ GridScore 10000000 2681867196515305502127107297513041071332793463821303808 20492814 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1297.1 s3_b17_l8_k272_1309.2 (by decide)
private theorem s3_b17_l8_k272_1311 : OddCensus 2873429139123541609421900675906829719285135854094254080 497735272193524227461954263871410865618692402934310 ∧ GridScore 10000000 2873429139123541609421900675906829719285135854094254080 20492938 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1298.1 s3_b17_l8_k272_1310.2 (by decide)
private theorem s3_b17_l8_k272_1312 : OddCensus 3064991081731777716716694054300618367237478244367204352 539639759674190884823093755315491274759485413729173 ∧ GridScore 10000000 3064991081731777716716694054300618367237478244367204352 20493056 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1299.1 s3_b17_l8_k272_1311.2 (by decide)
private theorem s3_b17_l8_k272_1313 : OddCensus 3448114966948249931306280811088195663142163024913104896 582609380854299431707616136918301963170305215678911 ∧ GridScore 10000000 3448114966948249931306280811088195663142163024913104896 20493268 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1300.1 s3_b17_l8_k272_1312.2 (by decide)
private theorem s3_b17_l8_k272_1314 : OddCensus 3831238852164722145895867567875772959046847805459005440 676088336146169838014686672449288015604149962507835 ∧ GridScore 10000000 3831238852164722145895867567875772959046847805459005440 20493465 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1301.1 s3_b17_l8_k272_1313.2 (by decide)
private theorem s3_b17_l8_k272_1315 : OddCensus 4214362737381194360485454324663350254951532586004905984 712962470732252703521669572455618848766551626515591 ∧ GridScore 10000000 4214362737381194360485454324663350254951532586004905984 20493635 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1304.1 s3_b17_l8_k272_1314.2 (by decide)
private theorem s3_b17_l8_k272_1316 : OddCensus 4597486622597666575075041081450927550856217366550806528 720088764007706943109749754546197484061748077317903 ∧ GridScore 10000000 4597486622597666575075041081450927550856217366550806528 20493778 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1305.1 s3_b17_l8_k272_1315.2 (by decide)
private theorem s3_b17_l8_k272_1317 : OddCensus 4980610507814138789664627838238504846760902147096707072 862556003679794939191417340082688184364640584320187 ∧ GridScore 10000000 4980610507814138789664627838238504846760902147096707072 20493923 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1305.1 s3_b17_l8_k272_1316.2 (by decide)
private theorem s3_b17_l8_k272_1318 : OddCensus 5363734393030611004254214595026082142665586927642607616 895147159801847979823990668270844879046972224266233 ∧ GridScore 10000000 5363734393030611004254214595026082142665586927642607616 20494052 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1305.1 s3_b17_l8_k272_1317.2 (by decide)
private theorem s3_b17_l8_k272_1319 : OddCensus 5746858278247083218843801351813659438570271708188508160 975161071017065956060580647099870057546139081599030 ∧ GridScore 10000000 5746858278247083218843801351813659438570271708188508160 20494174 :=
  checked_bundle (m:=175) (d:=110) (J:=3) (z:=5) s3_b17_l8_k272_1306.1 s3_b17_l8_k272_1318.2 (by decide)
private theorem s3_b17_l8_k272_1320 : OddCensus 6129982163463555433433388108601236734474956488734408704 1015456616854567500089586930365655666623229994710051 ∧ GridScore 10000000 6129982163463555433433388108601236734474956488734408704 20494285 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1308.1 s3_b17_l8_k272_1319.2 (by decide)
private theorem s3_b17_l8_k272_1321 : OddCensus 6896229933896499862612561622176391326284326049826209792 1109999715007689978844168669557257830368072931889115 ∧ GridScore 10000000 6896229933896499862612561622176391326284326049826209792 20494487 :=
  checked_bundle (m:=177) (d:=111) (J:=3) (z:=5) s3_b17_l8_k272_1305.1 s3_b17_l8_k272_1320.2 (by decide)
private theorem s3_b17_l8_k272_1322 : OddCensus 7662477704329444291791735135751545918093695610918010880 1294409401024657700402647262486934460951464802326792 ∧ GridScore 10000000 7662477704329444291791735135751545918093695610918010880 20494675 :=
  checked_bundle (m:=177) (d:=111) (J:=3) (z:=5) s3_b17_l8_k272_1306.1 s3_b17_l8_k272_1321.2 (by decide)
private theorem s3_b17_l8_k272_1323 : OddCensus 8428725474762388720970908649326700509903065172009811968 1386293885724936148499301230558644818557441739047133 ∧ GridScore 10000000 8428725474762388720970908649326700509903065172009811968 20494840 :=
  checked_bundle (m:=179) (d:=113) (J:=3) (z:=5) s3_b17_l8_k272_1316.1 s3_b17_l8_k272_1322.2 (by decide)
private theorem s3_b17_l8_k272_1324 : OddCensus 9194973245195333150150082162901855101712434733101613056 1435403324418090125250198922243225552046124313954799 ∧ GridScore 10000000 9194973245195333150150082162901855101712434733101613056 20494982 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1313.1 s3_b17_l8_k272_1323.2 (by decide)
private theorem s3_b17_l8_k272_1325 : OddCensus 9961221015628277579329255676477009693521804294193414144 1670925948071531203773128486701531487024314970618261 ∧ GridScore 10000000 9961221015628277579329255676477009693521804294193414144 20495122 :=
  checked_bundle (m:=177) (d:=111) (J:=3) (z:=5) s3_b17_l8_k272_1309.1 s3_b17_l8_k272_1324.2 (by decide)
private theorem s3_b17_l8_k272_1326 : OddCensus 10727468786061222008508429190052164285331173855285215232 1778954900186991070449898054111773334861325499360451 ∧ GridScore 10000000 10727468786061222008508429190052164285331173855285215232 20495250 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1315.1 s3_b17_l8_k272_1325.2 (by decide)
private theorem s3_b17_l8_k272_1327 : OddCensus 11493716556494166437687602703627318877140543416377016320 1858248476829988198304804776660614433525749742449570 ∧ GridScore 10000000 11493716556494166437687602703627318877140543416377016320 20495366 :=
  checked_bundle (m:=177) (d:=111) (J:=3) (z:=5) s3_b17_l8_k272_1311.1 s3_b17_l8_k272_1326.2 (by decide)
private theorem s3_b17_l8_k272_1328 : OddCensus 12259964326927110866866776217202473468949912977468817408 1992996987406605725783433321247645032460701848596635 ∧ GridScore 10000000 12259964326927110866866776217202473468949912977468817408 20495475 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1316.1 s3_b17_l8_k272_1327.2 (by decide)
private theorem s3_b17_l8_k272_1329 : OddCensus 13792459867792999725225123244352782652568652099652419584 2141746919025480979505291518070073567678369231734019 ∧ GridScore 10000000 13792459867792999725225123244352782652568652099652419584 20495670 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1317.1 s3_b17_l8_k272_1328.2 (by decide)
private theorem s3_b17_l8_k272_1330 : OddCensus 15324955408658888583583470271503091836187391221836021760 2467550472253699669760100521418486338078822503581834 ∧ GridScore 10000000 15324955408658888583583470271503091836187391221836021760 20495849 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1319.1 s3_b17_l8_k272_1329.2 (by decide)
private theorem s3_b17_l8_k272_1331 : OddCensus 16857450949524777441941817298653401019806130344019623936 2553876362112587122715143365350194378552113974013869 ∧ GridScore 10000000 16857450949524777441941817298653401019806130344019623936 20496001 :=
  checked_bundle (m:=180) (d:=113) (J:=3) (z:=5) s3_b17_l8_k272_1316.1 s3_b17_l8_k272_1330.2 (by decide)
private theorem s3_b17_l8_k272_1332 : OddCensus 18389946490390666300300164325803710203424869466203226112 2696343601784675118796810950886685078855006481016153 ∧ GridScore 10000000 18389946490390666300300164325803710203424869466203226112 20496135 :=
  checked_bundle (m:=180) (d:=113) (J:=3) (z:=5) s3_b17_l8_k272_1317.1 s3_b17_l8_k272_1331.2 (by decide)
private theorem s3_b17_l8_k272_1333 : OddCensus 19922442031256555158658511352954019387043608588386828288 3213195774043186760873458529468012535922057773447540 ∧ GridScore 10000000 19922442031256555158658511352954019387043608588386828288 20496270 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1322.1 s3_b17_l8_k272_1332.2 (by decide)
private theorem s3_b17_l8_k272_1334 : OddCensus 21454937572122444017016858380104328570662347710570430464 3480122248611129524425406642570331658070381169345227 ∧ GridScore 10000000 21454937572122444017016858380104328570662347710570430464 20496395 :=
  checked_bundle (m:=177) (d:=111) (J:=3) (z:=5) s3_b17_l8_k272_1318.1 s3_b17_l8_k272_1333.2 (by decide)
private theorem s3_b17_l8_k272_1335 : OddCensus 22987433112988332875375205407254637754281086832754032640 3518278744634412882355758193870953790746989484736853 ∧ GridScore 10000000 22987433112988332875375205407254637754281086832754032640 20496505 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1323.1 s3_b17_l8_k272_1334.2 (by decide)
private theorem s3_b17_l8_k272_1336 : OddCensus 24519928653854221733733552434404946937899825954937634816 3780586669218514532492301581886765421454626834213491 ∧ GridScore 10000000 24519928653854221733733552434404946937899825954937634816 20496608 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1324.1 s3_b17_l8_k272_1335.2 (by decide)
private theorem s3_b17_l8_k272_1337 : OddCensus 27584919735585999450450246488705565305137304199304839168 4229307778762903284400876842676302253651772265445925 ∧ GridScore 10000000 27584919735585999450450246488705565305137304199304839168 20496800 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1325.1 s3_b17_l8_k272_1336.2 (by decide)
private theorem s3_b17_l8_k272_1338 : OddCensus 30649910817317777167166940543006183672374782443672043520 4836744587356468368063653914011909159676341710280078 ∧ GridScore 10000000 30649910817317777167166940543006183672374782443672043520 20496976 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1327.1 s3_b17_l8_k272_1337.2 (by decide)
private theorem s3_b17_l8_k272_1339 : OddCensus 33714901899049554883883634597306802039612260688039247872 5013353306630774130641063712704801244826915156082487 ∧ GridScore 10000000 33714901899049554883883634597306802039612260688039247872 20497125 :=
  checked_bundle (m:=181) (d:=114) (J:=3) (z:=5) s3_b17_l8_k272_1329.1 s3_b17_l8_k272_1338.2 (by decide)
private theorem s3_b17_l8_k272_1340 : OddCensus 36779892980781332600600328651607420406849738932406452224 5338501144281291562983915708309525276005046764010193 ∧ GridScore 10000000 36779892980781332600600328651607420406849738932406452224 20497257 :=
  checked_bundle (m:=180) (d:=113) (J:=3) (z:=5) s3_b17_l8_k272_1325.1 s3_b17_l8_k272_1339.2 (by decide)
private theorem s3_b17_l8_k272_1341 : OddCensus 39844884062513110317317022705908038774087217176773656576 6298840526343970533061532444094704653105233569688230 ∧ GridScore 10000000 39844884062513110317317022705908038774087217176773656576 20497389 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1330.1 s3_b17_l8_k272_1340.2 (by decide)
private theorem s3_b17_l8_k272_1342 : OddCensus 42909875144244888034033716760208657141324695421140860928 6577465982668806174796917348257637268686616590336550 ∧ GridScore 10000000 42909875144244888034033716760208657141324695421140860928 20497507 :=
  checked_bundle (m:=180) (d:=113) (J:=3) (z:=5) s3_b17_l8_k272_1328.1 s3_b17_l8_k272_1341.2 (by decide)
private theorem s3_b17_l8_k272_1343 : OddCensus 45974866225976665750750410814509275508562173665508065280 6817846079931540590428057291974812322931209465393309 ∧ GridScore 10000000 45974866225976665750750410814509275508562173665508065280 20497613 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1331.1 s3_b17_l8_k272_1342.2 (by decide)
private theorem s3_b17_l8_k272_1344 : OddCensus 49039857307708443467467104868809893875799651909875269632 7380427599438736675640825658887826982757236645398437 ∧ GridScore 10000000 49039857307708443467467104868809893875799651909875269632 20497714 :=
  checked_bundle (m:=178) (d:=112) (J:=3) (z:=5) s3_b17_l8_k272_1332.1 s3_b17_l8_k272_1343.2 (by decide)
private theorem s3_b17_l8_k272_1345 : OddCensus 55169839471171998900900492977411130610274608398609678336 7968913266568340208576281353830477021549920193669732 ∧ GridScore 10000000 55169839471171998900900492977411130610274608398609678336 20497895 :=
  checked_bundle (m:=180) (d:=113) (J:=3) (z:=5) s3_b17_l8_k272_1330.1 s3_b17_l8_k272_1344.2 (by decide)
private theorem s3_b17_l8_k272_1346 : OddCensus 61299821634635554334333881086012367344749564887344087040 8972132955479667751334021003164183509268394612449750 ∧ GridScore 10000000 61299821634635554334333881086012367344749564887344087040 20498058 :=
  checked_bundle (m:=180) (d:=113) (J:=3) (z:=5) s3_b17_l8_k272_1331.1 s3_b17_l8_k272_1345.2 (by decide)
private theorem s3_b17_l8_k272_1347 : OddCensus 67429803798099109767767269194613604079224521376078495744 9972520553973489586672421231945757607948864114142861 ∧ GridScore 10000000 67429803798099109767767269194613604079224521376078495744 20498206 :=
  checked_bundle (m:=181) (d:=114) (J:=3) (z:=5) s3_b17_l8_k272_1337.1 s3_b17_l8_k272_1346.2 (by decide)
private theorem s3_b17_l8_k272_1348 : OddCensus 73559785961562665201200657303214840813699477864812904448 10341548666969455765014375420357679229851992582770644 ∧ GridScore 10000000 73559785961562665201200657303214840813699477864812904448 20498334 :=
  checked_bundle (m:=182) (d:=114) (J:=3) (z:=5) s3_b17_l8_k272_1330.1 s3_b17_l8_k272_1347.2 (by decide)
private theorem s3_b17_l8_k272_1349 : OddCensus 79689768125026220634634045411816077548174434353547313152 11732166440083090332649677891188317683277027704477074 ∧ GridScore 10000000 79689768125026220634634045411816077548174434353547313152 20498457 :=
  checked_bundle (m:=180) (d:=113) (J:=3) (z:=5) s3_b17_l8_k272_1334.1 s3_b17_l8_k272_1348.2 (by decide)
private theorem s3_b17_l8_k272_1350 : OddCensus 85819750288489776068067433520417314282649390842281721856 12517517113294524440823346194896344468876411574881363 ∧ GridScore 10000000 85819750288489776068067433520417314282649390842281721856 20498570 :=
  checked_bundle (m:=181) (d:=114) (J:=3) (z:=5) s3_b17_l8_k272_1340.1 s3_b17_l8_k272_1349.2 (by decide)
private theorem s3_b17_l8_k272_1351 : OddCensus 91949732451953331501500821629018551017124347331016130560 13398245769287304182427844896696286726103601748925755 ∧ GridScore 10000000 91949732451953331501500821629018551017124347331016130560 20498675 :=
  checked_bundle (m:=180) (d:=113) (J:=3) (z:=5) s3_b17_l8_k272_1337.1 s3_b17_l8_k272_1350.2 (by decide)
private theorem s3_b17_l8_k272_1352 : OddCensus 98079714615416886934934209737619787751599303819750539264 14315139568339744272230541702098285173348784697273738 ∧ GridScore 10000000 98079714615416886934934209737619787751599303819750539264 20498773 :=
  checked_bundle (m:=180) (d:=113) (J:=3) (z:=5) s3_b17_l8_k272_1337.1 s3_b17_l8_k272_1351.2 (by decide)
private theorem s3_b17_l8_k272_1353 : OddCensus 110339678942343997801800985954822261220549216797219356672 15432665242747420043835373875878995354376847238438713 ∧ GridScore 10000000 110339678942343997801800985954822261220549216797219356672 20498948 :=
  checked_bundle (m:=181) (d:=114) (J:=3) (z:=5) s3_b17_l8_k272_1343.1 s3_b17_l8_k272_1352.2 (by decide)
private theorem s3_b17_l8_k272_1354 : OddCensus 122599643269271108668667762172024734689499129774688174080 17822578432769893570214471885777738591823151070782399 ∧ GridScore 10000000 122599643269271108668667762172024734689499129774688174080 20499110 :=
  checked_bundle (m:=180) (d:=113) (J:=3) (z:=5) s3_b17_l8_k272_1339.1 s3_b17_l8_k272_1353.2 (by decide)
private theorem s3_b17_l8_k272_1355 : OddCensus 134859607596198219535534538389227208158449042752156991488 18935064223470256706271401826883102989100040667640146 ∧ GridScore 10000000 134859607596198219535534538389227208158449042752156991488 20499251 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1342.1 s3_b17_l8_k272_1354.2 (by decide)
private theorem s3_b17_l8_k272_1356 : OddCensus 147119571923125330402401314606429681627398955729625808896 19175444320732991121902541770600278043344633542696905 ∧ GridScore 10000000 147119571923125330402401314606429681627398955729625808896 20499370 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1343.1 s3_b17_l8_k272_1355.2 (by decide)
private theorem s3_b17_l8_k272_1357 : OddCensus 159379536250052441269268090823632155096348868707094626304 22894749298197308766783396107802032155117320773710967 ∧ GridScore 10000000 159379536250052441269268090823632155096348868707094626304 20499490 :=
  checked_bundle (m:=181) (d:=114) (J:=3) (z:=5) s3_b17_l8_k272_1347.1 s3_b17_l8_k272_1356.2 (by decide)
private theorem s3_b17_l8_k272_1358 : OddCensus 171639500576979552136134867040834628565298781684563443712 24657390396213466514582800350121080610142643252414334 ∧ GridScore 10000000 171639500576979552136134867040834628565298781684563443712 20499601 :=
  checked_bundle (m:=181) (d:=114) (J:=3) (z:=5) s3_b17_l8_k272_1348.1 s3_b17_l8_k272_1357.2 (by decide)
private theorem s3_b17_l8_k272_1359 : OddCensus 183899464903906663003001643258037102034248694662032261120 26090198378109556088328538864361956069019757326219414 ∧ GridScore 10000000 183899464903906663003001643258037102034248694662032261120 20499703 :=
  checked_bundle (m:=181) (d:=114) (J:=3) (z:=5) s3_b17_l8_k272_1349.1 s3_b17_l8_k272_1358.2 (by decide)
private theorem s3_b17_l8_k272_1360 : OddCensus 196159429230833773869868419475239575503198607639501078528 27508530316681843548545747721102382089888530728405144 ∧ GridScore 10000000 196159429230833773869868419475239575503198607639501078528 20499797 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1346.1 s3_b17_l8_k272_1359.2 (by decide)
private theorem s3_b17_l8_k272_1361 : OddCensus 220679357884687995603601971909644522441098433594438713344 30439840664078808876190881988792390998250719702959739 ∧ GridScore 10000000 220679357884687995603601971909644522441098433594438713344 20499970 :=
  checked_bundle (m:=182) (d:=114) (J:=3) (z:=5) s3_b17_l8_k272_1343.1 s3_b17_l8_k272_1360.2 (by decide)
private theorem s3_b17_l8_k272_1362 : OddCensus 245199286538542217337335524344049469378998259549376348160 34728653128389372011345234977799715683568803719538402 ∧ GridScore 10000000 245199286538542217337335524344049469378998259549376348160 20500128 :=
  checked_bundle (m:=180) (d:=113) (J:=3) (z:=5) s3_b17_l8_k272_1347.1 s3_b17_l8_k272_1361.2 (by decide)
private theorem s3_b17_l8_k272_1363 : OddCensus 269719215192396439071069076778454416316898085504313982976 36969713149787118677353665335639452932990941671052223 ∧ GridScore 10000000 269719215192396439071069076778454416316898085504313982976 20500266 :=
  checked_bundle (m:=181) (d:=114) (J:=3) (z:=5) s3_b17_l8_k272_1353.1 s3_b17_l8_k272_1362.2 (by decide)
private theorem s3_b17_l8_k272_1364 : OddCensus 294239143846250660804802629212859363254797911459251617792 38113442250890205245376813853947218166930449903532947 ∧ GridScore 10000000 294239143846250660804802629212859363254797911459251617792 20500384 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1351.1 s3_b17_l8_k272_1363.2 (by decide)
private theorem s3_b17_l8_k272_1365 : OddCensus 318759072500104882538536181647264310192697737414189252608 44608800080129927583917734383966290122457814767060768 ∧ GridScore 10000000 318759072500104882538536181647264310192697737414189252608 20500501 :=
  checked_bundle (m:=180) (d:=113) (J:=3) (z:=5) s3_b17_l8_k272_1350.1 s3_b17_l8_k272_1364.2 (by decide)
private theorem s3_b17_l8_k272_1366 : OddCensus 343279001153959104272269734081669257130597563369126887424 46326660844751046372521585072442659655410407431697703 ∧ GridScore 10000000 343279001153959104272269734081669257130597563369126887424 20500605 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1353.1 s3_b17_l8_k272_1365.2 (by decide)
private theorem s3_b17_l8_k272_1367 : OddCensus 367798929807813326006003286516074204068497389324064522240 51102157413661870808921052385884282142142878100421124 ∧ GridScore 10000000 367798929807813326006003286516074204068497389324064522240 20500705 :=
  checked_bundle (m:=182) (d:=114) (J:=3) (z:=5) s3_b17_l8_k272_1349.1 s3_b17_l8_k272_1366.2 (by decide)
private theorem s3_b17_l8_k272_1368 : OddCensus 392318858461667547739736838950479151006397215279002157056 54440229353073078423166454205373799598299246989445465 ∧ GridScore 10000000 392318858461667547739736838950479151006397215279002157056 20500798 :=
  checked_bundle (m:=181) (d:=114) (J:=3) (z:=5) s3_b17_l8_k272_1357.1 s3_b17_l8_k272_1367.2 (by decide)
private theorem s3_b17_l8_k272_1369 : OddCensus 441358715769375991207203943819289044882196867188877426688 56007858945874608300694855262759500150340312899550934 ∧ GridScore 10000000 441358715769375991207203943819289044882196867188877426688 20500957 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1355.1 s3_b17_l8_k272_1368.2 (by decide)
private theorem s3_b17_l8_k272_1370 : OddCensus 490398573077084434674671048688098938757996519098752696320 66146343141002385626944091782991162176564305044273553 ∧ GridScore 10000000 490398573077084434674671048688098938757996519098752696320 20501107 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1357.1 s3_b17_l8_k272_1369.2 (by decide)
private theorem s3_b17_l8_k272_1371 : OddCensus 539438430384792878142138153556908832633796171008627965952 70918245444659933665783735711416737155216700130107605 ∧ GridScore 10000000 539438430384792878142138153556908832633796171008627965952 20501239 :=
  checked_bundle (m:=185) (d:=116) (J:=3) (z:=5) s3_b17_l8_k272_1354.1 s3_b17_l8_k272_1370.2 (by decide)
private theorem s3_b17_l8_k272_1372 : OddCensus 588478287692501321609605258425718726509595822918503235584 72030731235360296801840665652522101552493589726965352 ∧ GridScore 10000000 588478287692501321609605258425718726509595822918503235584 20501351 :=
  checked_bundle (m:=185) (d:=116) (J:=3) (z:=5) s3_b17_l8_k272_1355.1 s3_b17_l8_k272_1371.2 (by decide)
private theorem s3_b17_l8_k272_1373 : OddCensus 637518145000209765077072363294528620385395474828378505216 83117722400288370940180927874916977831748939076271326 ∧ GridScore 10000000 637518145000209765077072363294528620385395474828378505216 20501460 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1360.1 s3_b17_l8_k272_1372.2 (by decide)
private theorem s3_b17_l8_k272_1374 : OddCensus 686558002307918208544539468163338514261195126738253774848 92044487676338082105433190704606116076524373059205669 ∧ GridScore 10000000 686558002307918208544539468163338514261195126738253774848 20501564 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1361.1 s3_b17_l8_k272_1373.2 (by decide)
private theorem s3_b17_l8_k272_1375 : OddCensus 735597859615626652012006573032148408136994778648129044480 96516644332396624668717657370927044285635924106056382 ∧ GridScore 10000000 735597859615626652012006573032148408136994778648129044480 20501658 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1362.1 s3_b17_l8_k272_1374.2 (by decide)
private theorem s3_b17_l8_k272_1376 : OddCensus 784637716923335095479473677900958302012794430558004314112 102695443452797349934454899610239777145842636144708180 ∧ GridScore 10000000 784637716923335095479473677900958302012794430558004314112 20501746 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1362.1 s3_b17_l8_k272_1375.2 (by decide)
private theorem s3_b17_l8_k272_1377 : OddCensus 882717431538751982414407887638578089764393734377754853376 111115302594595821866200572207392247255471486134873799 ∧ GridScore 10000000 882717431538751982414407887638578089764393734377754853376 20501904 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1363.1 s3_b17_l8_k272_1376.2 (by decide)
private theorem s3_b17_l8_k272_1378 : OddCensus 980797146154168869349342097376197877515993038197505392640 129596953317085051924534867971305446131729593862605601 ∧ GridScore 10000000 980797146154168869349342097376197877515993038197505392640 20502051 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1366.1 s3_b17_l8_k272_1377.2 (by decide)
private theorem s3_b17_l8_k272_1379 : OddCensus 1078876860769585756284276307113817665267592342017255931904 134372449885995876360934335284747068618462064531329022 ∧ GridScore 10000000 1078876860769585756284276307113817665267592342017255931904 20502176 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1367.1 s3_b17_l8_k272_1378.2 (by decide)
private theorem s3_b17_l8_k272_1380 : OddCensus 1176956575385002643219210516851437453019191645837006471168 139278151418208613852708138161622286626659499330458832 ∧ GridScore 10000000 1176956575385002643219210516851437453019191645837006471168 20502284 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1369.1 s3_b17_l8_k272_1379.2 (by decide)
private theorem s3_b17_l8_k272_1381 : OddCensus 1275036290000419530154144726589057240770790949656757010432 159052241511113487138948115530410638371286787492946525 ∧ GridScore 10000000 1275036290000419530154144726589057240770790949656757010432 20502388 :=
  checked_bundle (m:=184) (d:=116) (J:=3) (z:=5) s3_b17_l8_k272_1372.1 s3_b17_l8_k272_1380.2 (by decide)
private theorem s3_b17_l8_k272_1382 : OddCensus 1373116004615836417089078936326677028522390253476507549696 173405042233488388349702457809701424494267841633935096 ∧ GridScore 10000000 1373116004615836417089078936326677028522390253476507549696 20502486 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1369.1 s3_b17_l8_k272_1381.2 (by decide)
private theorem s3_b17_l8_k272_1383 : OddCensus 1471195719231253304024013146064296816273989557296258088960 188735054649397182479997023902260045875183481688073639 ∧ GridScore 10000000 1471195719231253304024013146064296816273989557296258088960 20502578 :=
  checked_bundle (m:=184) (d:=116) (J:=3) (z:=5) s3_b17_l8_k272_1374.1 s3_b17_l8_k272_1382.2 (by decide)
private theorem s3_b17_l8_k272_1384 : OddCensus 1569275433846670190958947355801916604025588861116008628224 195823684153160941993803660059710916869695479776469452 ∧ GridScore 10000000 1569275433846670190958947355801916604025588861116008628224 20502662 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1371.1 s3_b17_l8_k272_1383.2 (by decide)
private theorem s3_b17_l8_k272_1385 : OddCensus 1765434863077503964828815775277156179528787468755509706752 215294859981544728587402646739676495840520960077526552 ∧ GridScore 10000000 1765434863077503964828815775277156179528787468755509706752 20502815 :=
  checked_bundle (m:=185) (d:=116) (J:=3) (z:=5) s3_b17_l8_k272_1369.1 s3_b17_l8_k272_1384.2 (by decide)
private theorem s3_b17_l8_k272_1386 : OddCensus 1961594292308337738698684194752395755031986076395010785280 249945298651107953115086468336360765057330164119869872 ∧ GridScore 10000000 1961594292308337738698684194752395755031986076395010785280 20502957 :=
  checked_bundle (m:=183) (d:=115) (J:=3) (z:=5) s3_b17_l8_k272_1373.1 s3_b17_l8_k272_1385.2 (by decide)
private theorem s3_b17_l8_k272_1387 : OddCensus 2157753721539171512568552614227635330535184684034511863808 263057229277064635772744223168652617238274296967872178 ∧ GridScore 10000000 2157753721539171512568552614227635330535184684034511863808 20503079 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1375.1 s3_b17_l8_k272_1386.2 (by decide)
private theorem s3_b17_l8_k272_1388 : OddCensus 2353913150770005286438421033702874906038383291674012942336 277655887539263832970227138005117820208109858996689595 ∧ GridScore 10000000 2353913150770005286438421033702874906038383291674012942336 20503187 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1377.1 s3_b17_l8_k272_1387.2 (by decide)
private theorem s3_b17_l8_k272_1389 : OddCensus 2550072580000839060308289453178114481541581899313514020864 310961232788865477231902352867897595087764560493928779 ∧ GridScore 10000000 2550072580000839060308289453178114481541581899313514020864 20503289 :=
  checked_bundle (m:=185) (d:=116) (J:=3) (z:=5) s3_b17_l8_k272_1372.1 s3_b17_l8_k272_1388.2 (by decide)
private theorem s3_b17_l8_k272_1390 : OddCensus 2746232009231672834178157872653354057044780506953015099392 337772684497920065804568075218462412322527559939875346 ∧ GridScore 10000000 2746232009231672834178157872653354057044780506953015099392 20503384 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1378.1 s3_b17_l8_k272_1389.2 (by decide)
private theorem s3_b17_l8_k272_1391 : OddCensus 2942391438462506608048026292128593632547979114592516177920 357522822735788282583279509832801108893492118355831699 ∧ GridScore 10000000 2942391438462506608048026292128593632547979114592516177920 20503471 :=
  checked_bundle (m:=185) (d:=116) (J:=3) (z:=5) s3_b17_l8_k272_1374.1 s3_b17_l8_k272_1390.2 (by decide)
private theorem s3_b17_l8_k272_1392 : OddCensus 3138550867693340381917894711603833208051177722232017256448 382951441642036026859857834032563858366953255295938866 ∧ GridScore 10000000 3138550867693340381917894711603833208051177722232017256448 20503553 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1379.1 s3_b17_l8_k272_1391.2 (by decide)
private theorem s3_b17_l8_k272_1393 : OddCensus 3530869726155007929657631550554312359057574937511019413504 408863118928115503794987964226998997800244346785670219 ∧ GridScore 10000000 3530869726155007929657631550554312359057574937511019413504 20503698 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1381.1 s3_b17_l8_k272_1392.2 (by decide)
private theorem s3_b17_l8_k272_1394 : OddCensus 3923188584616675477397368389504791510063972152790021570560 464851065886657407781748947955721177161384994142112739 ∧ GridScore 10000000 3923188584616675477397368389504791510063972152790021570560 20503830 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1382.1 s3_b17_l8_k272_1393.2 (by decide)
private theorem s3_b17_l8_k272_1395 : OddCensus 4315507443078343025137105228455270661070369368069023727616 497280966615016813392241453398813685606409144327871288 ∧ GridScore 10000000 4315507443078343025137105228455270661070369368069023727616 20503946 :=
  checked_bundle (m:=188) (d:=118) (J:=3) (z:=5) s3_b17_l8_k272_1380.1 s3_b17_l8_k272_1394.2 (by decide)
private theorem s3_b17_l8_k272_1396 : OddCensus 4707826301540010572876842067405749812076766583348025884672 517055056707921686678481430767602037351036432490358981 ∧ GridScore 10000000 4707826301540010572876842067405749812076766583348025884672 20504046 :=
  checked_bundle (m:=188) (d:=118) (J:=3) (z:=5) s3_b17_l8_k272_1381.1 s3_b17_l8_k272_1395.2 (by decide)
private theorem s3_b17_l8_k272_1397 : OddCensus 5100145160001678120616578906356228963083163798627028041728 590011176107047753571462419784559034983957299016612093 ∧ GridScore 10000000 5100145160001678120616578906356228963083163798627028041728 20504143 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1385.1 s3_b17_l8_k272_1396.2 (by decide)
private theorem s3_b17_l8_k272_1398 : OddCensus 5492464018463345668356315745306708114089561013906030198784 663461078124068868046856121873981124723525503556535982 ∧ GridScore 10000000 5492464018463345668356315745306708114089561013906030198784 20504236 :=
  checked_bundle (m:=185) (d:=116) (J:=3) (z:=5) s3_b17_l8_k272_1381.1 s3_b17_l8_k272_1397.2 (by decide)
private theorem s3_b17_l8_k272_1399 : OddCensus 5884782876925013216096052584257187265095958229185032355840 679408691638734663532810637662966549619870229122411668 ∧ GridScore 10000000 5884782876925013216096052584257187265095958229185032355840 20504319 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1387.1 s3_b17_l8_k272_1398.2 (by decide)
private theorem s3_b17_l8_k272_1400 : OddCensus 6277101735386680763835789423207666416102355444464034512896 721043837874901666308817279112397942858029822337865617 ∧ GridScore 10000000 6277101735386680763835789423207666416102355444464034512896 20504396 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1387.1 s3_b17_l8_k272_1399.2 (by decide)
private theorem s3_b17_l8_k272_1401 : OddCensus 7061739452310015859315263101108624718115149875022038827008 810582987622869510543982050261074313945679679079376167 ∧ GridScore 10000000 7061739452310015859315263101108624718115149875022038827008 20504540 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1389.1 s3_b17_l8_k272_1400.2 (by decide)
private theorem s3_b17_l8_k272_1402 : OddCensus 7846377169233350954794736779009583020127944305580043141120 919432846143296238511544705561730347976295496428116782 ∧ GridScore 10000000 7846377169233350954794736779009583020127944305580043141120 20504671 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1390.1 s3_b17_l8_k272_1401.2 (by decide)
private theorem s3_b17_l8_k272_1403 : OddCensus 8631014886156686050274210456910541322140738736138047455232 969935825380387875891943725065931538753616024351532849 ∧ GridScore 10000000 8631014886156686050274210456910541322140738736138047455232 20504784 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1393.1 s3_b17_l8_k272_1402.2 (by decide)
private theorem s3_b17_l8_k272_1404 : OddCensus 9415652603080021145753684134811499624153533166696051769344 1025923772338929779878704708794653718114756671707975369 ∧ GridScore 10000000 9415652603080021145753684134811499624153533166696051769344 20504884 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1394.1 s3_b17_l8_k272_1403.2 (by decide)
private theorem s3_b17_l8_k272_1405 : OddCensus 10200290320003356241233157812712457926166327597254056083456 1157063865518159687605991160367992506406650656135727451 ∧ GridScore 10000000 10200290320003356241233157812712457926166327597254056083456 20504979 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1393.1 s3_b17_l8_k272_1404.2 (by decide)
private theorem s3_b17_l8_k272_1406 : OddCensus 10984928036926691336712631490613416228179122027812060397568 1252529860727808781432112797925779606342866230849362839 ∧ GridScore 10000000 10984928036926691336712631490613416228179122027812060397568 20505067 :=
  checked_bundle (m:=188) (d:=118) (J:=3) (z:=5) s3_b17_l8_k272_1391.1 s3_b17_l8_k272_1405.2 (by decide)
private theorem s3_b17_l8_k272_1407 : OddCensus 11769565753850026432192105168514374530191916458370064711680 1329983891338356868912374282387441550369601008636950268 ∧ GridScore 10000000 11769565753850026432192105168514374530191916458370064711680 20505148 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1395.1 s3_b17_l8_k272_1406.2 (by decide)
private theorem s3_b17_l8_k272_1408 : OddCensus 12554203470773361527671578846415332832204710888928069025792 1412022298149729008307271215337532767165453826539744316 ∧ GridScore 10000000 12554203470773361527671578846415332832204710888928069025792 20505223 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1395.1 s3_b17_l8_k272_1407.2 (by decide)
private theorem s3_b17_l8_k272_1409 : OddCensus 14123478904620031718630526202217249436230299750044077654016 1538859511477082006400348893667295374100633929134350107 ∧ GridScore 10000000 14123478904620031718630526202217249436230299750044077654016 20505360 :=
  checked_bundle (m:=188) (d:=118) (J:=3) (z:=5) s3_b17_l8_k272_1394.1 s3_b17_l8_k272_1408.2 (by decide)
private theorem s3_b17_l8_k272_1410 : OddCensus 15692754338466701909589473558019166040255888611160086282240 1750290819803845511780608056728983582035532901818814884 ∧ GridScore 10000000 15692754338466701909589473558019166040255888611160086282240 20505484 :=
  checked_bundle (m:=188) (d:=118) (J:=3) (z:=5) s3_b17_l8_k272_1395.1 s3_b17_l8_k272_1409.2 (by decide)
private theorem s3_b17_l8_k272_1411 : OddCensus 17262029772313372100548420913821082644281477472276094910464 1927231193062782880655893531197136777084191657057916288 ∧ GridScore 10000000 17262029772313372100548420913821082644281477472276094910464 20505596 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1399.1 s3_b17_l8_k272_1410.2 (by decide)
private theorem s3_b17_l8_k272_1412 : OddCensus 18831305206160042291507368269622999248307066333392103538688 2001679001407279011614750083123151882750704340253047815 ∧ GridScore 10000000 18831305206160042291507368269622999248307066333392103538688 20505693 :=
  checked_bundle (m:=190) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1394.1 s3_b17_l8_k272_1411.2 (by decide)
private theorem s3_b17_l8_k272_1413 : OddCensus 20400580640006712482466315625424915852332655194508112166912 2267813105888714607704214500991173077281265441620264382 ∧ GridScore 10000000 20400580640006712482466315625424915852332655194508112166912 20505786 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1401.1 s3_b17_l8_k272_1412.2 (by decide)
private theorem s3_b17_l8_k272_1414 : OddCensus 21969856073853382673425262981226832456358244055624120795136 2372617591511068806134333127163262891137045218266189424 ∧ GridScore 10000000 21969856073853382673425262981226832456358244055624120795136 20505870 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1403.1 s3_b17_l8_k272_1413.2 (by decide)
private theorem s3_b17_l8_k272_1415 : OddCensus 23539131507700052864384210337028749060383832916740129423360 2511057913858942664006483855298354937756778047324927897 ∧ GridScore 10000000 23539131507700052864384210337028749060383832916740129423360 20505947 :=
  checked_bundle (m:=188) (d:=118) (J:=3) (z:=5) s3_b17_l8_k272_1400.1 s3_b17_l8_k272_1414.2 (by decide)
private theorem s3_b17_l8_k272_1416 : OddCensus 25108406941546723055343157692830665664409421777856138051584 2760247113535568995260229307391481447994478532616052656 ∧ GridScore 10000000 25108406941546723055343157692830665664409421777856138051584 20506021 :=
  checked_bundle (m:=186) (d:=117) (J:=3) (z:=5) s3_b17_l8_k272_1403.1 s3_b17_l8_k272_1415.2 (by decide)
private theorem s3_b17_l8_k272_1417 : OddCensus 28246957809240063437261052404434498872460599500088155308032 2935747980084625897722980080442577229202981263546950729 ∧ GridScore 10000000 28246957809240063437261052404434498872460599500088155308032 20506151 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1406.1 s3_b17_l8_k272_1416.2 (by decide)
private theorem s3_b17_l8_k272_1418 : OddCensus 31385508676933403819178947116038332080511777222320172564480 3375776770732682310646616378273796660502254698020263521 ∧ GridScore 10000000 31385508676933403819178947116038332080511777222320172564480 20506271 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1408.1 s3_b17_l8_k272_1417.2 (by decide)
private theorem s3_b17_l8_k272_1419 : OddCensus 34524059544626744201096841827642165288562954944552189820928 3570744092874789244628322378857537601990459198606154583 ∧ GridScore 10000000 34524059544626744201096841827642165288562954944552189820928 20506375 :=
  checked_bundle (m:=191) (d:=120) (J:=3) (z:=5) s3_b17_l8_k272_1405.1 s3_b17_l8_k272_1418.2 (by decide)
private theorem s3_b17_l8_k272_1420 : OddCensus 37662610412320084583014736539245998496614132666784207077376 3666210088084438338454444016415324701926674773319789971 ∧ GridScore 10000000 37662610412320084583014736539245998496614132666784207077376 20506464 :=
  checked_bundle (m:=191) (d:=120) (J:=3) (z:=5) s3_b17_l8_k272_1406.1 s3_b17_l8_k272_1419.2 (by decide)
private theorem s3_b17_l8_k272_1421 : OddCensus 40801161280013424964932631250849831704665310389016224333824 4275117998839071186216908980504180016325705450865196719 ∧ GridScore 10000000 40801161280013424964932631250849831704665310389016224333824 20506552 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1410.1 s3_b17_l8_k272_1420.2 (by decide)
private theorem s3_b17_l8_k272_1422 : OddCensus 43939712147706765346850525962453664912716488111248241590272 4724317537063090370186174378638913219455520627284689838 ∧ GridScore 10000000 43939712147706765346850525962453664912716488111248241590272 20506635 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1411.1 s3_b17_l8_k272_1421.2 (by decide)
private theorem s3_b17_l8_k272_1423 : OddCensus 47078263015400105728768420674057498120767665833480258846720 4807042533668640872099528887317814587517562728082360965 ∧ GridScore 10000000 47078263015400105728768420674057498120767665833480258846720 20506708 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1412.1 s3_b17_l8_k272_1422.2 (by decide)
private theorem s3_b17_l8_k272_1424 : OddCensus 50216813883093446110686315385661331328818843555712276103168 5353712991376212654237471185605302052524809668232508847 ∧ GridScore 10000000 50216813883093446110686315385661331328818843555712276103168 20506780 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1413.1 s3_b17_l8_k272_1423.2 (by decide)
private theorem s3_b17_l8_k272_1425 : OddCensus 56493915618480126874522104808868997744921199000176310616064 5739053830224703038716067692196858136857275283661365204 ∧ GridScore 10000000 56493915618480126874522104808868997744921199000176310616064 20506907 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1414.1 s3_b17_l8_k272_1424.2 (by decide)
private theorem s3_b17_l8_k272_1426 : OddCensus 62771017353866807638357894232076664161023554444640345128960 6679478870440421228984421676511122972272550857974551466 ∧ GridScore 10000000 62771017353866807638357894232076664161023554444640345128960 20507026 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1416.1 s3_b17_l8_k272_1425.2 (by decide)
private theorem s3_b17_l8_k272_1427 : OddCensus 69048119089253488402193683655284330577125909889104379641856 7095173560601973721748876937970263268448882526561118646 ∧ GridScore 10000000 69048119089253488402193683655284330577125909889104379641856 20507129 :=
  checked_bundle (m:=191) (d:=120) (J:=3) (z:=5) s3_b17_l8_k272_1413.1 s3_b17_l8_k272_1426.2 (by decide)
private theorem s3_b17_l8_k272_1428 : OddCensus 75325220824640169166029473078491996993228265333568414154752 7199978046224327920178995564142353082304662303207043688 ∧ GridScore 10000000 75325220824640169166029473078491996993228265333568414154752 20507216 :=
  checked_bundle (m:=191) (d:=120) (J:=3) (z:=5) s3_b17_l8_k272_1414.1 s3_b17_l8_k272_1427.2 (by decide)
private theorem s3_b17_l8_k272_1429 : OddCensus 81602322560026849929865262501699663409330620778032448667648 8417153940542079288564720269071303266687070378510487591 ∧ GridScore 10000000 81602322560026849929865262501699663409330620778032448667648 20507302 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1418.1 s3_b17_l8_k272_1428.2 (by decide)
private theorem s3_b17_l8_k272_1430 : OddCensus 87879424295413530693701051924907329825432976222496483180544 8900934804171376779549402106827396741047490135481849568 ∧ GridScore 10000000 87879424295413530693701051924907329825432976222496483180544 20507380 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1419.1 s3_b17_l8_k272_1429.2 (by decide)
private theorem s3_b17_l8_k272_1431 : OddCensus 94156526030800211457536841348114996241535331666960517693440 9276937152607162059424001624804650111460391548978416271 ∧ GridScore 10000000 94156526030800211457536841348114996241535331666960517693440 20507451 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1420.1 s3_b17_l8_k272_1430.2 (by decide)
private theorem s3_b17_l8_k272_1432 : OddCensus 100433627766186892221372630771322662657637687111424552206336 10394726767749780723597558132343958568052357234004596696 ∧ GridScore 10000000 100433627766186892221372630771322662657637687111424552206336 20507520 :=
  checked_bundle (m:=192) (d:=121) (J:=3) (z:=5) s3_b17_l8_k272_1422.1 s3_b17_l8_k272_1431.2 (by decide)
private theorem s3_b17_l8_k272_1433 : OddCensus 112987831236960253749044209617737995489842398000352621232128 10811784774944677915695316034326172888741884826017435979 ∧ GridScore 10000000 112987831236960253749044209617737995489842398000352621232128 20507640 :=
  checked_bundle (m:=191) (d:=120) (J:=3) (z:=5) s3_b17_l8_k272_1419.1 s3_b17_l8_k272_1432.2 (by decide)
private theorem s3_b17_l8_k272_1434 : OddCensus 125542034707733615276715788464153328322047108889280690257920 12114090883832641788032603281128732536470004671966284933 ∧ GridScore 10000000 125542034707733615276715788464153328322047108889280690257920 20507748 :=
  checked_bundle (m:=191) (d:=120) (J:=3) (z:=5) s3_b17_l8_k272_1420.1 s3_b17_l8_k272_1433.2 (by decide)
private theorem s3_b17_l8_k272_1435 : OddCensus 138096238178506976804387367310568661154251819778208759283712 13743582224308860366486579512332691375189951660299283089 ∧ GridScore 10000000 138096238178506976804387367310568661154251819778208759283712 20507848 :=
  checked_bundle (m:=193) (d:=121) (J:=3) (z:=5) s3_b17_l8_k272_1418.1 s3_b17_l8_k272_1434.2 (by decide)
private theorem s3_b17_l8_k272_1436 : OddCensus 150650441649280338332058946156983993986456530667136828309504 13938549546450967300468285512916432316678156160885174151 ∧ GridScore 10000000 150650441649280338332058946156983993986456530667136828309504 20507933 :=
  checked_bundle (m:=193) (d:=121) (J:=3) (z:=5) s3_b17_l8_k272_1419.1 s3_b17_l8_k272_1435.2 (by decide)
private theorem s3_b17_l8_k272_1437 : OddCensus 163204645120053699859730525003399326818661241556064897335296 15668603556773473878700019370520767517644701169199283059 ∧ GridScore 10000000 163204645120053699859730525003399326818661241556064897335296 20508014 :=
  checked_bundle (m:=191) (d:=120) (J:=3) (z:=5) s3_b17_l8_k272_1423.1 s3_b17_l8_k272_1436.2 (by decide)
private theorem s3_b17_l8_k272_1438 : OddCensus 175758848590827061387402103849814659650865952444992966361088 17747277794934094420636538437157095284167414982709969016 ∧ GridScore 10000000 175758848590827061387402103849814659650865952444992966361088 20508092 :=
  checked_bundle (m:=189) (d:=119) (J:=3) (z:=5) s3_b17_l8_k272_1427.1 s3_b17_l8_k272_1437.2 (by decide)
private theorem s3_b17_l8_k272_1439 : OddCensus 188313052061600422915073682696229992483070663333921035386880 17807454967007850823827723784644583614776317996013500864 ∧ GridScore 10000000 188313052061600422915073682696229992483070663333921035386880 20508160 :=
  checked_bundle (m:=191) (d:=120) (J:=3) (z:=5) s3_b17_l8_k272_1425.1 s3_b17_l8_k272_1438.2 (by decide)
private theorem s3_b17_l8_k272_1440 : OddCensus 200867255532373784442745261542645325315275374222849104412672 19954720120901883792607243378203620997983497841561900692 ∧ GridScore 10000000 200867255532373784442745261542645325315275374222849104412672 20508227 :=
  checked_bundle (m:=191) (d:=120) (J:=3) (z:=5) s3_b17_l8_k272_1426.1 s3_b17_l8_k272_1439.2 (by decide)
private theorem s3_b17_l8_k272_1441 : OddCensus 225975662473920507498088419235475990979684796000705242464256 21577254924741751063882864248907533841951733781383681438 ∧ GridScore 10000000 225975662473920507498088419235475990979684796000705242464256 20508347 :=
  checked_bundle (m:=191) (d:=120) (J:=3) (z:=5) s3_b17_l8_k272_1427.1 s3_b17_l8_k272_1440.2 (by decide)
private theorem s3_b17_l8_k272_1442 : OddCensus 251084069415467230553431576928306656644094217778561380515840 24042739646546955406988544792971278702134503575030551981 ∧ GridScore 10000000 251084069415467230553431576928306656644094217778561380515840 20508454 :=
  checked_bundle (m:=192) (d:=121) (J:=3) (z:=5) s3_b17_l8_k272_1433.1 s3_b17_l8_k272_1441.2 (by decide)
private theorem s3_b17_l8_k272_1443 : OddCensus 276192476357013953608774734621137322308503639556417518567424 25548944686697801887221636100642172987577194778430600809 ∧ GridScore 10000000 276192476357013953608774734621137322308503639556417518567424 20508547 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1431.1 s3_b17_l8_k272_1442.2 (by decide)
private theorem s3_b17_l8_k272_1444 : OddCensus 301300883298560676664117892313967987972913061334273656619008 26666734301840420551395192608181481444169160463456781234 ∧ GridScore 10000000 301300883298560676664117892313967987972913061334273656619008 20508628 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1432.1 s3_b17_l8_k272_1443.2 (by decide)
private theorem s3_b17_l8_k272_1445 : OddCensus 326409290240107399719461050006798653637322483112129794670592 30949777238511038360702436774031568362468665981044894725 ∧ GridScore 10000000 326409290240107399719461050006798653637322483112129794670592 20508708 :=
  checked_bundle (m:=192) (d:=121) (J:=3) (z:=5) s3_b17_l8_k272_1436.1 s3_b17_l8_k272_1444.2 (by decide)
private theorem s3_b17_l8_k272_1446 : OddCensus 351517697181654122774804207699629319301731904889985932722176 33741746934832658707407462609976851296788065979486493733 ∧ GridScore 10000000 351517697181654122774804207699629319301731904889985932722176 20508782 :=
  checked_bundle (m:=191) (d:=120) (J:=3) (z:=5) s3_b17_l8_k272_1433.1 s3_b17_l8_k272_1445.2 (by decide)
private theorem s3_b17_l8_k272_1447 : OddCensus 376626104123200845830147365392459984966141326667842070773760 34569967659062441723404631882870918679634156524932305919 ∧ GridScore 10000000 376626104123200845830147365392459984966141326667842070773760 20508848 :=
  checked_bundle (m:=192) (d:=121) (J:=3) (z:=5) s3_b17_l8_k272_1437.1 s3_b17_l8_k272_1446.2 (by decide)
private theorem s3_b17_l8_k272_1448 : OddCensus 401734511064747568885490523085290650630550748445698208825344 38151593525444820108183031226088975689365156504477559896 ∧ GridScore 10000000 401734511064747568885490523085290650630550748445698208825344 20508912 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1435.1 s3_b17_l8_k272_1447.2 (by decide)
private theorem s3_b17_l8_k272_1449 : OddCensus 451951324947841014996176838470951981959369592001410484928512 41498143128478314891117447534520642712115448120841655400 ∧ GridScore 10000000 451951324947841014996176838470951981959369592001410484928512 20509027 :=
  checked_bundle (m:=193) (d:=121) (J:=3) (z:=5) s3_b17_l8_k272_1432.1 s3_b17_l8_k272_1448.2 (by decide)
private theorem s3_b17_l8_k272_1450 : OddCensus 502168138830934461106863153856613313288188435557122761031680 46523232615765466320269756962525291107059571484235940433 ∧ GridScore 10000000 502168138830934461106863153856613313288188435557122761031680 20509130 :=
  checked_bundle (m:=191) (d:=120) (J:=3) (z:=5) s3_b17_l8_k272_1436.1 s3_b17_l8_k272_1449.2 (by decide)
private theorem s3_b17_l8_k272_1451 : OddCensus 552384952714027907217549469242274644617007279112835037134848 50351470035189130479422992736319629367009924454917869940 ∧ GridScore 10000000 552384952714027907217549469242274644617007279112835037134848 20509222 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1439.1 s3_b17_l8_k272_1450.2 (by decide)
private theorem s3_b17_l8_k272_1452 : OddCensus 602601766597121353328235784627935975945826122668547313238016 52135264071438425276693600986936676363165398427543658670 ∧ GridScore 10000000 602601766597121353328235784627935975945826122668547313238016 20509301 :=
  checked_bundle (m:=195) (d:=123) (J:=3) (z:=5) s3_b17_l8_k272_1444.1 s3_b17_l8_k272_1451.2 (by decide)
private theorem s3_b17_l8_k272_1453 : OddCensus 652818580480214799438922100013597307274644966224259589341184 60046858945748868071718520108211622787492967489245975674 ∧ GridScore 10000000 652818580480214799438922100013597307274644966224259589341184 20509378 :=
  checked_bundle (m:=191) (d:=120) (J:=3) (z:=5) s3_b17_l8_k272_1439.1 s3_b17_l8_k272_1452.2 (by decide)
private theorem s3_b17_l8_k272_1454 : OddCensus 703035394363308245549608415399258638603463809779971865444352 64722758481773554976482630982565085892426511648661013326 ∧ GridScore 10000000 703035394363308245549608415399258638603463809779971865444352 20509449 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1442.1 s3_b17_l8_k272_1453.2 (by decide)
private theorem s3_b17_l8_k272_1455 : OddCensus 753252208246401691660294730784919969932282653335684141547520 67507630824654364157899835040815241091083185980594380899 ∧ GridScore 10000000 753252208246401691660294730784919969932282653335684141547520 20509514 :=
  checked_bundle (m:=193) (d:=121) (J:=3) (z:=5) s3_b17_l8_k272_1437.1 s3_b17_l8_k272_1454.2 (by decide)
private theorem s3_b17_l8_k272_1456 : OddCensus 803469022129495137770981046170581301261101496891396417650688 74123348074558150155160170758810059465683532344640371501 ∧ GridScore 10000000 803469022129495137770981046170581301261101496891396417650688 20509576 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1443.1 s3_b17_l8_k272_1455.2 (by decide)
private theorem s3_b17_l8_k272_1457 : OddCensus 903902649895682029992353676941903963918739184002820969857024 75482756904112340034788096035694050072519570151813334848 ∧ GridScore 10000000 903902649895682029992353676941903963918739184002820969857024 20509681 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1444.1 s3_b17_l8_k272_1456.2 (by decide)
private theorem s3_b17_l8_k272_1458 : OddCensus 1004336277661868922213726307713226626576376871114245522063360 87901803607828277757994157439462898428877477284127540608 ∧ GridScore 10000000 1004336277661868922213726307713226626576376871114245522063360 20509779 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1445.1 s3_b17_l8_k272_1457.2 (by decide)
private theorem s3_b17_l8_k272_1459 : OddCensus 1104769905428055814435098938484549289234014558225670074269696 95486385560322811225064855881090569444202210812679889009 ∧ GridScore 10000000 1104769905428055814435098938484549289234014558225670074269696 20509866 :=
  checked_bundle (m:=196) (d:=123) (J:=3) (z:=5) s3_b17_l8_k272_1443.1 s3_b17_l8_k272_1458.2 (by decide)
private theorem s3_b17_l8_k272_1460 : OddCensus 1205203533194242706656471569255871951891652245337094626476032 96604175175465429889238412388629877900794176497706069434 ∧ GridScore 10000000 1205203533194242706656471569255871951891652245337094626476032 20509939 :=
  checked_bundle (m:=196) (d:=123) (J:=3) (z:=5) s3_b17_l8_k272_1444.1 s3_b17_l8_k272_1459.2 (by decide)
private theorem s3_b17_l8_k272_1461 : OddCensus 1305637160960429598877844200027194614549289932448519178682368 114722177031886194116206802675789495654641062653376485821 ∧ GridScore 10000000 1305637160960429598877844200027194614549289932448519178682368 20510013 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1449.1 s3_b17_l8_k272_1460.2 (by decide)
private theorem s3_b17_l8_k272_1462 : OddCensus 1406070788726616491099216830798517277206927619559943730888704 127641651071807094243803560572368223337399515509350080201 ∧ GridScore 10000000 1406070788726616491099216830798517277206927619559943730888704 20510083 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1450.1 s3_b17_l8_k272_1461.2 (by decide)
private theorem s3_b17_l8_k272_1463 : OddCensus 1506504416492803383320589461569839939864565306671368283095040 127883270286218665459257929341712905487643587631496863123 ∧ GridScore 10000000 1506504416492803383320589461569839939864565306671368283095040 20510144 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1450.1 s3_b17_l8_k272_1462.2 (by decide)
private theorem s3_b17_l8_k272_1464 : OddCensus 1606938044258990275541962092341162602522202993782792835301376 139847511472687649532309982353426005185652342216904884899 ∧ GridScore 10000000 1606938044258990275541962092341162602522202993782792835301376 20510203 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1451.1 s3_b17_l8_k272_1463.2 (by decide)
private theorem s3_b17_l8_k272_1465 : OddCensus 1807805299791364059984707353883807927837478368005641939714048 149767309275982264243479407841961813619866217804256765898 ∧ GridScore 10000000 1807805299791364059984707353883807927837478368005641939714048 20510307 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1452.1 s3_b17_l8_k272_1464.2 (by decide)
private theorem s3_b17_l8_k272_1466 : OddCensus 2008672555323737844427452615426453253152753742228491044126720 173709292469971775650847592669729600770066517973264484518 ∧ GridScore 10000000 2008672555323737844427452615426453253152753742228491044126720 20510404 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1453.1 s3_b17_l8_k272_1465.2 (by decide)
private theorem s3_b17_l8_k272_1467 : OddCensus 2209539810856111628870197876969098578468029116451340148539392 183814776426162078504884040993536967768027468124119565245 ∧ GridScore 10000000 2209539810856111628870197876969098578468029116451340148539392 20510488 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1456.1 s3_b17_l8_k272_1466.2 (by decide)
private theorem s3_b17_l8_k272_1468 : OddCensus 2410407066388485413312943138511743903783304490674189252952064 185174185255716268384511966270420958374863505931292528592 ∧ GridScore 10000000 2410407066388485413312943138511743903783304490674189252952064 20510558 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1457.1 s3_b17_l8_k272_1467.2 (by decide)
private theorem s3_b17_l8_k272_1469 : OddCensus 2611274321920859197755688400054389229098579864897038357364736 221689205496516527269512437548887073807326727094736212768 ∧ GridScore 10000000 2611274321920859197755688400054389229098579864897038357364736 20510629 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1457.1 s3_b17_l8_k272_1468.2 (by decide)
private theorem s3_b17_l8_k272_1470 : OddCensus 2812141577453232982198433661597034554413855239119887461777408 239566360665836078321090680433686077033989051734284233826 ∧ GridScore 10000000 2812141577453232982198433661597034554413855239119887461777408 20510695 :=
  checked_bundle (m:=196) (d:=123) (J:=3) (z:=5) s3_b17_l8_k272_1454.1 s3_b17_l8_k272_1469.2 (by decide)
private theorem s3_b17_l8_k272_1471 : OddCensus 3013008832985606766641178923139679879729130613342736566190080 250621878948734676035970502197838127190045509578649385988 ∧ GridScore 10000000 3013008832985606766641178923139679879729130613342736566190080 20510755 :=
  checked_bundle (m:=194) (d:=122) (J:=3) (z:=5) s3_b17_l8_k272_1458.1 s3_b17_l8_k272_1470.2 (by decide)
private theorem s3_b17_l8_k272_1472 : OddCensus 3213876088517980551083924184682325205044405987565585670602752 261141317702871322413824217740720240354310080166924860050 ∧ GridScore 10000000 3213876088517980551083924184682325205044405987565585670602752 20510810 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1460.1 s3_b17_l8_k272_1471.2 (by decide)
private theorem s3_b17_l8_k272_1473 : OddCensus 3615610599582728119969414707767615855674956736011283879428096 285295079524987368048317755377039239442394618254561199448 ∧ GridScore 10000000 3615610599582728119969414707767615855674956736011283879428096 20510909 :=
  checked_bundle (m:=196) (d:=123) (J:=3) (z:=5) s3_b17_l8_k272_1457.1 s3_b17_l8_k272_1472.2 (by decide)
private theorem s3_b17_l8_k272_1474 : OddCensus 4017345110647475688854905230852906506305507484456982088253440 332682846665515810440445426671032286027065033404000049308 ∧ GridScore 10000000 4017345110647475688854905230852906506305507484456982088253440 20511002 :=
  checked_bundle (m:=196) (d:=123) (J:=3) (z:=5) s3_b17_l8_k272_1458.1 s3_b17_l8_k272_1473.2 (by decide)
private theorem s3_b17_l8_k272_1475 : OddCensus 4419079621712223257740395753938197156936058232902680297078784 356752736827768412759663271948004868144979377109705568030 ∧ GridScore 10000000 4419079621712223257740395753938197156936058232902680297078784 20511083 :=
  checked_bundle (m:=198) (d:=125) (J:=3) (z:=5) s3_b17_l8_k272_1468.1 s3_b17_l8_k272_1474.2 (by decide)
private theorem s3_b17_l8_k272_1476 : OddCensus 4820814132776970826625886277023487807566608981348378505904128 369150165979190120942927148311415630224554089363215153386 ∧ GridScore 10000000 4820814132776970826625886277023487807566608981348378505904128 20511153 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1465.1 s3_b17_l8_k272_1475.2 (by decide)
private theorem s3_b17_l8_k272_1477 : OddCensus 5222548643841718395511376800108778458197159729794076714729472 429440660963198736136501291687807279709453634807498282721 ∧ GridScore 10000000 5222548643841718395511376800108778458197159729794076714729472 20511222 :=
  checked_bundle (m:=196) (d:=123) (J:=3) (z:=5) s3_b17_l8_k272_1461.1 s3_b17_l8_k272_1476.2 (by decide)
private theorem s3_b17_l8_k272_1478 : OddCensus 5624283154906465964396867323194069108827710478239774923554816 458043347305171899379193716580354238523887307572817549605 ∧ GridScore 10000000 5624283154906465964396867323194069108827710478239774923554816 20511285 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1467.1 s3_b17_l8_k272_1477.2 (by decide)
private theorem s3_b17_l8_k272_1479 : OddCensus 6026017665971213533282357846279359759458261226685473132380160 477570474654343712148474028243954887770768667802743304123 ∧ GridScore 10000000 6026017665971213533282357846279359759458261226685473132380160 20511342 :=
  checked_bundle (m:=196) (d:=123) (J:=3) (z:=5) s3_b17_l8_k272_1463.1 s3_b17_l8_k272_1478.2 (by decide)
private theorem s3_b17_l8_k272_1480 : OddCensus 6427752177035961102167848369364650410088811975131171341205504 512624140712573815981114216025513665289795738788310686997 ∧ GridScore 10000000 6427752177035961102167848369364650410088811975131171341205504 20511396 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1468.1 s3_b17_l8_k272_1479.2 (by decide)
private theorem s3_b17_l8_k272_1481 : OddCensus 7231221199165456239938829415535231711349913472022567758856192 568640645720647863370262291137866801941020859072721815058 ∧ GridScore 10000000 7231221199165456239938829415535231711349913472022567758856192 20511495 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1470.1 s3_b17_l8_k272_1480.2 (by decide)
private theorem s3_b17_l8_k272_1482 : OddCensus 8034690221294951377709810461705813012611014968913964176506880 634541878179348425260004048019382306248249284806826564092 ∧ GridScore 10000000 8034690221294951377709810461705813012611014968913964176506880 20511583 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1471.1 s3_b17_l8_k272_1481.2 (by decide)
private theorem s3_b17_l8_k272_1483 : OddCensus 8838159243424446515480791507876394313872116465805360594157568 656907150416583773588304480886832289779916953394405615084 ∧ GridScore 10000000 8838159243424446515480791507876394313872116465805360594157568 20511658 :=
  checked_bundle (m:=199) (d:=125) (J:=3) (z:=5) s3_b17_l8_k272_1468.1 s3_b17_l8_k272_1482.2 (by decide)
private theorem s3_b17_l8_k272_1484 : OddCensus 9641628265553941653251772554046975615133217962696757011808256 711299325826703583524883195050097408439042499197397320318 ∧ GridScore 10000000 9641628265553941653251772554046975615133217962696757011808256 20511726 :=
  checked_bundle (m:=199) (d:=125) (J:=3) (z:=5) s3_b17_l8_k272_1470.1 s3_b17_l8_k272_1483.2 (by decide)
private theorem s3_b17_l8_k272_1485 : OddCensus 10445097287683436791022753600217556916394319459588153429458944 826294274247733488014202842727303373387612744411656421156 ∧ GridScore 10000000 10445097287683436791022753600217556916394319459588153429458944 20511792 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1474.1 s3_b17_l8_k272_1484.2 (by decide)
private theorem s3_b17_l8_k272_1486 : OddCensus 11248566309812931928793734646388138217655420956479549847109632 903585548987833817055713262172551391664599481525682113923 ∧ GridScore 10000000 11248566309812931928793734646388138217655420956479549847109632 20511854 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1475.1 s3_b17_l8_k272_1485.2 (by decide)
private theorem s3_b17_l8_k272_1487 : OddCensus 12052035331942427066564715692558719518916522453370946264760320 905209878585788054508282623121639409656699056007101536750 ∧ GridScore 10000000 12052035331942427066564715692558719518916522453370946264760320 20511908 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1475.1 s3_b17_l8_k272_1486.2 (by decide)
private theorem s3_b17_l8_k272_1488 : OddCensus 12855504354071922204335696738729300820177623950262342682411008 972453021913011726866408434602413625887445736150350718978 ∧ GridScore 10000000 12855504354071922204335696738729300820177623950262342682411008 20511959 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1476.1 s3_b17_l8_k272_1487.2 (by decide)
private theorem s3_b17_l8_k272_1489 : OddCensus 14462442398330912479877658831070463422699826944045135517712384 1116191917414795469477536937988715688337950922249692712069 ∧ GridScore 10000000 14462442398330912479877658831070463422699826944045135517712384 20512056 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1478.1 s3_b17_l8_k272_1488.2 (by decide)
private theorem s3_b17_l8_k272_1490 : OddCensus 16069380442589902755419620923411626025222029937827928353013760 1243786143517616973143971758937955227895076643777678237504 ∧ GridScore 10000000 16069380442589902755419620923411626025222029937827928353013760 20512143 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1479.1 s3_b17_l8_k272_1489.2 (by decide)
private theorem s3_b17_l8_k272_1491 : OddCensus 17676318486848893030961583015752788627744232931610721188315136 1308035293334571226914103219999327200941515833979104616564 ∧ GridScore 10000000 17676318486848893030961583015752788627744232931610721188315136 20512217 :=
  checked_bundle (m:=200) (d:=126) (J:=3) (z:=5) s3_b17_l8_k272_1481.1 s3_b17_l8_k272_1490.2 (by decide)
private theorem s3_b17_l8_k272_1492 : OddCensus 19283256531107883306503545108093951230266435925393514023616512 1373936525793271788803844976880842705248744259713209365598 ∧ GridScore 10000000 19283256531107883306503545108093951230266435925393514023616512 20512282 :=
  checked_bundle (m:=200) (d:=126) (J:=3) (z:=5) s3_b17_l8_k272_1482.1 s3_b17_l8_k272_1491.2 (by decide)
private theorem s3_b17_l8_k272_1493 : OddCensus 20890194575366873582045507200435113832788638919176306858917888 1620140403745829542954949519182836462977245132340719884961 ∧ GridScore 10000000 20890194575366873582045507200435113832788638919176306858917888 20512347 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1482.1 s3_b17_l8_k272_1492.2 (by decide)
private theorem s3_b17_l8_k272_1494 : OddCensus 22497132619625863857587469292776276435310841912959099694219264 1691956553614742578990595502566541993802429357446093403227 ∧ GridScore 10000000 22497132619625863857587469292776276435310841912959099694219264 20512405 :=
  checked_bundle (m:=199) (d:=125) (J:=3) (z:=5) s3_b17_l8_k272_1480.1 s3_b17_l8_k272_1493.2 (by decide)
private theorem s3_b17_l8_k272_1495 : OddCensus 24104070663884854133129431385117439037833044906741892529520640 1753821433932623057085543183234101372803356311189197552524 ∧ GridScore 10000000 24104070663884854133129431385117439037833044906741892529520640 20512457 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1483.1 s3_b17_l8_k272_1494.2 (by decide)
private theorem s3_b17_l8_k272_1496 : OddCensus 25711008708143844408671393477458601640355247900524685364822016 1916280708096392557919276406683005381772726218290249028675 ∧ GridScore 10000000 25711008708143844408671393477458601640355247900524685364822016 20512507 :=
  checked_bundle (m:=197) (d:=124) (J:=3) (z:=5) s3_b17_l8_k272_1484.1 s3_b17_l8_k272_1495.2 (by decide)
private theorem s3_b17_l8_k272_1497 : OddCensus 28924884796661824959755317662140926845399653888090271035424768 2049740773661950940871381591868616300463409627196165823568 ∧ GridScore 10000000 28924884796661824959755317662140926845399653888090271035424768 20512596 :=
  checked_bundle (m:=199) (d:=125) (J:=3) (z:=5) s3_b17_l8_k272_1482.1 s3_b17_l8_k272_1496.2 (by decide)
private theorem s3_b17_l8_k272_1498 : OddCensus 32138760885179805510839241846823252050444059875655856706027520 2307972528479620041801578282044271949697604019515301417806 ∧ GridScore 10000000 32138760885179805510839241846823252050444059875655856706027520 20512676 :=
  checked_bundle (m:=199) (d:=125) (J:=3) (z:=5) s3_b17_l8_k272_1483.1 s3_b17_l8_k272_1497.2 (by decide)
private theorem s3_b17_l8_k272_1499 : OddCensus 35352636973697786061923166031505577255488465863221442376630272 2591183161716493809982233927620669161716264421767321801116 ∧ GridScore 10000000 35352636973697786061923166031505577255488465863221442376630272 20512750 :=
  checked_bundle (m:=199) (d:=125) (J:=3) (z:=5) s3_b17_l8_k272_1484.1 s3_b17_l8_k272_1498.2 (by decide)
private theorem s3_b17_l8_k272_1500 : OddCensus 38566513062215766613007090216187902460532871850787028047233024 2660331431639834259381222286959001928845856046592489983772 ∧ GridScore 10000000 38566513062215766613007090216187902460532871850787028047233024 20512813 :=
  checked_bundle (m:=201) (d:=126) (J:=3) (z:=5) s3_b17_l8_k272_1482.1 s3_b17_l8_k272_1499.2 (by decide)
private theorem s3_b17_l8_k272_1501 : OddCensus 41780389150733747164091014400870227665577277838352613717835776 3028008221809691827925348938895490400979439569591110425964 ∧ GridScore 10000000 41780389150733747164091014400870227665577277838352613717835776 20512874 :=
  checked_bundle (m:=199) (d:=125) (J:=3) (z:=5) s3_b17_l8_k272_1487.1 s3_b17_l8_k272_1500.2 (by decide)
private theorem s3_b17_l8_k272_1502 : OddCensus 44994265239251727715174938585552552870621683825918199388438528 3222423144828080197663447299034493702749981696979166369363 ∧ GridScore 10000000 44994265239251727715174938585552552870621683825918199388438528 20512930 :=
  checked_bundle (m:=200) (d:=126) (J:=3) (z:=5) s3_b17_l8_k272_1492.1 s3_b17_l8_k272_1501.2 (by decide)
private theorem s3_b17_l8_k272_1503 : OddCensus 48208141327769708266258862770234878075666089813483785059041280 3474856743219132995496499511070772345363218159565258144529 ∧ GridScore 10000000 48208141327769708266258862770234878075666089813483785059041280 20512982 :=
  checked_bundle (m:=199) (d:=125) (J:=3) (z:=5) s3_b17_l8_k272_1489.1 s3_b17_l8_k272_1502.2 (by decide)
private theorem s3_b17_l8_k272_1504 : OddCensus 51422017416287688817342786954917203280710495801049370729644032 3710723225799566748098395768378978011065744883296814687775 ∧ GridScore 10000000 51422017416287688817342786954917203280710495801049370729644032 20513031 :=
  checked_bundle (m:=199) (d:=125) (J:=3) (z:=5) s3_b17_l8_k272_1489.1 s3_b17_l8_k272_1503.2 (by decide)
private theorem s3_b17_l8_k272_1505 : OddCensus 57849769593323649919510635324281853690799307776180542070849536 3972005376774393147717065969818482569804841235908345957042 ∧ GridScore 10000000 57849769593323649919510635324281853690799307776180542070849536 20513117 :=
  checked_bundle (m:=200) (d:=126) (J:=3) (z:=5) s3_b17_l8_k272_1495.1 s3_b17_l8_k272_1504.2 (by decide)
private theorem s3_b17_l8_k272_1506 : OddCensus 64277521770359611021678483693646504100888119751311713412055040 4603118024706963968982831496419132948433898098938368356838 ∧ GridScore 10000000 64277521770359611021678483693646504100888119751311713412055040 20513197 :=
  checked_bundle (m:=199) (d:=125) (J:=3) (z:=5) s3_b17_l8_k272_1491.1 s3_b17_l8_k272_1505.2 (by decide)
private theorem s3_b17_l8_k272_1507 : OddCensus 70705273947395572123846332063011154510976931726442884753260544 4873577596109260336880221770632294502376542889257327936699 ∧ GridScore 10000000 70705273947395572123846332063011154510976931726442884753260544 20513266 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1494.1 s3_b17_l8_k272_1506.2 (by decide)
private theorem s3_b17_l8_k272_1508 : OddCensus 77133026124431533226014180432375804921065743701574056094466048 4935442476427140814975169451299853881377469843000432085996 ∧ GridScore 10000000 77133026124431533226014180432375804921065743701574056094466048 20513325 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1495.1 s3_b17_l8_k272_1507.2 (by decide)
private theorem s3_b17_l8_k272_1509 : OddCensus 83560778301467494328182028801740455331154555676705227435671552 5918459075979148945929518107497240957218491808846044407893 ∧ GridScore 10000000 83560778301467494328182028801740455331154555676705227435671552 20513385 :=
  checked_bundle (m:=200) (d:=126) (J:=3) (z:=5) s3_b17_l8_k272_1499.1 s3_b17_l8_k272_1508.2 (by decide)
private theorem s3_b17_l8_k272_1510 : OddCensus 89988530478503455430349877171105105741243367651836398776877056 6346384702094072423579895729929076324917536135926606155274 ∧ GridScore 10000000 89988530478503455430349877171105105741243367651836398776877056 20513440 :=
  checked_bundle (m:=200) (d:=126) (J:=3) (z:=5) s3_b17_l8_k272_1500.1 s3_b17_l8_k272_1509.2 (by decide)
private theorem s3_b17_l8_k272_1511 : OddCensus 96416282655539416532517725540469756151332179626967570118082560 6724981459879308645644553583202792395981914444123024433494 ∧ GridScore 10000000 96416282655539416532517725540469756151332179626967570118082560 20513490 :=
  checked_bundle (m:=200) (d:=126) (J:=3) (z:=5) s3_b17_l8_k272_1501.1 s3_b17_l8_k272_1510.2 (by decide)
private theorem s3_b17_l8_k272_1512 : OddCensus 102844034832575377634685573909834406561420991602098741459288064 7080404092221396678636017684142900712558774317232153218014 ∧ GridScore 10000000 102844034832575377634685573909834406561420991602098741459288064 20513536 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1498.1 s3_b17_l8_k272_1511.2 (by decide)
private theorem s3_b17_l8_k272_1513 : OddCensus 115699539186647299839021270648563707381598615552361084141699072 7831190094314080559449197900052960240596176596546187811564 ∧ GridScore 10000000 115699539186647299839021270648563707381598615552361084141699072 20513621 :=
  checked_bundle (m:=201) (d:=126) (J:=3) (z:=5) s3_b17_l8_k272_1495.1 s3_b17_l8_k272_1512.2 (by decide)
private theorem s3_b17_l8_k272_1514 : OddCensus 128555043540719222043356967387293008201776239502623426824110080 8959578191388205130233432874942222135684485962519348468758 ∧ GridScore 10000000 128555043540719222043356967387293008201776239502623426824110080 20513699 :=
  checked_bundle (m:=199) (d:=125) (J:=3) (z:=5) s3_b17_l8_k272_1499.1 s3_b17_l8_k272_1513.2 (by decide)
private theorem s3_b17_l8_k272_1515 : OddCensus 141410547894791144247692664126022309021953863452885769506521088 9517465233878818374295872936279435562308553547706216968337 ∧ GridScore 10000000 141410547894791144247692664126022309021953863452885769506521088 20513767 :=
  checked_bundle (m:=200) (d:=126) (J:=3) (z:=5) s3_b17_l8_k272_1505.1 s3_b17_l8_k272_1514.2 (by decide)
private theorem s3_b17_l8_k272_1516 : OddCensus 154266052248863066452028360864751609842131487403148112188932096 9838098828208168511275752047202277362511445223187727211473 ∧ GridScore 10000000 154266052248863066452028360864751609842131487403148112188932096 20513825 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1503.1 s3_b17_l8_k272_1515.2 (by decide)
private theorem s3_b17_l8_k272_1517 : OddCensus 167121556602934988656364057603480910662309111353410454871343104 11517209457019191955254258929048210494450202878216975314225 ∧ GridScore 10000000 167121556602934988656364057603480910662309111353410454871343104 20513883 :=
  checked_bundle (m:=200) (d:=126) (J:=3) (z:=5) s3_b17_l8_k272_1507.1 s3_b17_l8_k272_1516.2 (by decide)
private theorem s3_b17_l8_k272_1518 : OddCensus 179977060957006910860699754342210211482486735303672797553754112 11926057983010687542441131639982863841240125065436432290722 ∧ GridScore 10000000 179977060957006910860699754342210211482486735303672797553754112 20513934 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1505.1 s3_b17_l8_k272_1517.2 (by decide)
private theorem s3_b17_l8_k272_1519 : OddCensus 192832565311078833065035451080939512302664359253935140236165120 13156955989112120998531440133593588513967473378519427524364 ∧ GridScore 10000000 192832565311078833065035451080939512302664359253935140236165120 20513983 :=
  checked_bundle (m:=201) (d:=126) (J:=3) (z:=5) s3_b17_l8_k272_1501.1 s3_b17_l8_k272_1518.2 (by decide)
private theorem s3_b17_l8_k272_1520 : OddCensus 205688069665150755269371147819668813122841983204197482918576128 14100575930432705248728097437013242169118143748024067627847 ∧ GridScore 10000000 205688069665150755269371147819668813122841983204197482918576128 20514029 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1506.1 s3_b17_l8_k272_1519.2 (by decide)
private theorem s3_b17_l8_k272_1521 : OddCensus 231399078373294599678042541297127414763197231104722168283398144 14480305603910694088644048255497111407099810438434135686412 ∧ GridScore 10000000 231399078373294599678042541297127414763197231104722168283398144 20514108 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1508.1 s3_b17_l8_k272_1520.2 (by decide)
private theorem s3_b17_l8_k272_1522 : OddCensus 257110087081438444086713934774586016403552479005246853648220160 17054132724709961098543210045727374737227889170185365275045 ∧ GridScore 10000000 257110087081438444086713934774586016403552479005246853648220160 20514182 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1509.1 s3_b17_l8_k272_1521.2 (by decide)
private theorem s3_b17_l8_k272_1523 : OddCensus 282821095789582288495385328252044618043907726905771539013042176 18544533615262217555441827837929810272525914675972053244447 ∧ GridScore 10000000 282821095789582288495385328252044618043907726905771539013042176 20514248 :=
  checked_bundle (m:=204) (d:=128) (J:=3) (z:=5) s3_b17_l8_k272_1507.1 s3_b17_l8_k272_1522.2 (by decide)
private theorem s3_b17_l8_k272_1524 : OddCensus 308532104497726132904056721729503219684262974806296224377864192 18606398495580098033536775518597369651526841629715157393744 ∧ GridScore 10000000 308532104497726132904056721729503219684262974806296224377864192 20514303 :=
  checked_bundle (m:=204) (d:=128) (J:=3) (z:=5) s3_b17_l8_k272_1508.1 s3_b17_l8_k272_1523.2 (by decide)
private theorem s3_b17_l8_k272_1525 : OddCensus 334243113205869977312728115206961821324618222706820909742686208 21397698783446726589139335890438787001142285210382708618638 ∧ GridScore 10000000 334243113205869977312728115206961821324618222706820909742686208 20514357 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1512.1 s3_b17_l8_k272_1524.2 (by decide)
private theorem s3_b17_l8_k272_1526 : OddCensus 359954121914013821721399508684420422964973470607345595107508224 23691890085028857354973716376778574478428649309254356149517 ∧ GridScore 10000000 359954121914013821721399508684420422964973470607345595107508224 20514408 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1513.1 s3_b17_l8_k272_1525.2 (by decide)
private theorem s3_b17_l8_k272_1527 : OddCensus 385665130622157666130070902161879024605328718507870280472330240 24867683403860793919681564215270984678555053621575521136118 ∧ GridScore 10000000 385665130622157666130070902161879024605328718507870280472330240 20514455 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1514.1 s3_b17_l8_k272_1526.2 (by decide)
private theorem s3_b17_l8_k272_1528 : OddCensus 411376139330301510538742295639337626245683966408394965837152256 26458493925108052798626377349303860932842110387481138402854 ∧ GridScore 10000000 411376139330301510538742295639337626245683966408394965837152256 20514498 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1514.1 s3_b17_l8_k272_1527.2 (by decide)
private theorem s3_b17_l8_k272_1529 : OddCensus 462798156746589199356085082594254829526394462209444336566796288 28927825083175275058613509655596792413956126414055134412305 ∧ GridScore 10000000 462798156746589199356085082594254829526394462209444336566796288 20514577 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1516.1 s3_b17_l8_k272_1528.2 (by decide)
private theorem s3_b17_l8_k272_1530 : OddCensus 514220174162876888173427869549172032807104958010493707296440320 33383029111471451543897438248628578495955794878080196869300 ∧ GridScore 10000000 514220174162876888173427869549172032807104958010493707296440320 20514650 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1518.1 s3_b17_l8_k272_1529.2 (by decide)
private theorem s3_b17_l8_k272_1531 : OddCensus 565642191579164576990770656504089236087815453811543078026084352 35557547058893469250184404045658956823833813560667832206425 ∧ GridScore 10000000 565642191579164576990770656504089236087815453811543078026084352 20514713 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1520.1 s3_b17_l8_k272_1530.2 (by decide)
private theorem s3_b17_l8_k272_1532 : OddCensus 617064208995452265808113443459006439368525949612592448755728384 35937276732371458090100354864142826061815480251077900264990 ∧ GridScore 10000000 617064208995452265808113443459006439368525949612592448755728384 20514766 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1521.1 s3_b17_l8_k272_1531.2 (by decide)
private theorem s3_b17_l8_k272_1533 : OddCensus 668486226411739954625456230413923642649236445413641819485372416 41033144458490768195344694346555688580526762455709291684493 ∧ GridScore 10000000 668486226411739954625456230413923642649236445413641819485372416 20514818 :=
  checked_bundle (m:=203) (d:=128) (J:=3) (z:=5) s3_b17_l8_k272_1524.1 s3_b17_l8_k272_1532.2 (by decide)
private theorem s3_b17_l8_k272_1534 : OddCensus 719908243828027643442799017368840845929946941214691190215016448 44705705507608612788595497802121760238553888990640863754396 ∧ GridScore 10000000 719908243828027643442799017368840845929946941214691190215016448 20514866 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1521.1 s3_b17_l8_k272_1533.2 (by decide)
private theorem s3_b17_l8_k272_1535 : OddCensus 771330261244315332260141804323758049210657437015740560944660480 48610496710485157534760292852287817732873005782581172028127 ∧ GridScore 10000000 771330261244315332260141804323758049210657437015740560944660480 20514912 :=
  checked_bundle (m:=203) (d:=128) (J:=3) (z:=5) s3_b17_l8_k272_1526.1 s3_b17_l8_k272_1534.2 (by decide)
private theorem s3_b17_l8_k272_1536 : OddCensus 822752278660603021077484591278675252491367932816789931674304512 50791855188271244035721235431565941633600346348680804261611 ∧ GridScore 10000000 822752278660603021077484591278675252491367932816789931674304512 20514954 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1524.1 s3_b17_l8_k272_1535.2 (by decide)
private theorem s3_b17_l8_k272_1537 : OddCensus 925596313493178398712170165188509659052788924418888673133592576 55493173661369565744328866457389658717547925798578311609656 ∧ GridScore 10000000 925596313493178398712170165188509659052788924418888673133592576 20515029 :=
  checked_bundle (m:=204) (d:=128) (J:=3) (z:=5) s3_b17_l8_k272_1521.1 s3_b17_l8_k272_1536.2 (by decide)
private theorem s3_b17_l8_k272_1538 : OddCensus 1028440348325753776346855739098344065614209916020987414592880640 64349582857122716320649290509326445866892817889834374820510 ∧ GridScore 10000000 1028440348325753776346855739098344065614209916020987414592880640 20515099 :=
  checked_bundle (m:=202) (d:=127) (J:=3) (z:=5) s3_b17_l8_k272_1525.1 s3_b17_l8_k272_1537.2 (by decide)
private theorem s3_b17_l8_k272_1539 : OddCensus 1131284383158329153981541313008178472175630907623086156052168704 69372436182029580801538990566595290242273450012768667560010 ∧ GridScore 10000000 1131284383158329153981541313008178472175630907623086156052168704 20515161 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1528.1 s3_b17_l8_k272_1538.2 (by decide)
private theorem s3_b17_l8_k272_1540 : OddCensus 1234128417990904531616226886918012878737051899225184897511456768 71841767340096803061526122872888221723387466039342663569461 ∧ GridScore 10000000 1234128417990904531616226886918012878737051899225184897511456768 20515214 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1529.1 s3_b17_l8_k272_1539.2 (by decide)
private theorem s3_b17_l8_k272_1541 : OddCensus 1336972452823479909250912460827847285298472890827283638970744832 80125700581768405517064002821436190617199014669931421278610 ∧ GridScore 10000000 1336972452823479909250912460827847285298472890827283638970744832 20515264 :=
  checked_bundle (m:=204) (d:=128) (J:=3) (z:=5) s3_b17_l8_k272_1524.1 s3_b17_l8_k272_1540.2 (by decide)
private theorem s3_b17_l8_k272_1542 : OddCensus 1439816487656055286885598034737681691859893882429382380430032896 87025456932623361547538204770242865132744969409689608315745 ∧ GridScore 10000000 1439816487656055286885598034737681691859893882429382380430032896 20515311 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1530.1 s3_b17_l8_k272_1541.2 (by decide)
private theorem s3_b17_l8_k272_1543 : OddCensus 1542660522488630664520283608647516098421314874031481121889320960 92046670180793643447781746713266153329175508242827982688257 ∧ GridScore 10000000 1542660522488630664520283608647516098421314874031481121889320960 20515354 :=
  checked_bundle (m:=204) (d:=128) (J:=3) (z:=5) s3_b17_l8_k272_1526.1 s3_b17_l8_k272_1542.2 (by decide)
private theorem s3_b17_l8_k272_1544 : OddCensus 1645504557321206042154969182557350504982735865633579863348609024 99989341609751055590611070425898004884511244160953086497948 ∧ GridScore 10000000 1645504557321206042154969182557350504982735865633579863348609024 20515395 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1532.1 s3_b17_l8_k272_1543.2 (by decide)
private theorem s3_b17_l8_k272_1545 : OddCensus 1851192626986356797424340330377019318105577848837777346267185152 105404057843873060199713614172492832544673771893640585420227 ∧ GridScore 10000000 1851192626986356797424340330377019318105577848837777346267185152 20515467 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1533.1 s3_b17_l8_k272_1544.2 (by decide)
private theorem s3_b17_l8_k272_1546 : OddCensus 2056880696651507552693711478196688131228419832041974829185761280 119805104457221286793692570932381761530058733334894039779419 ∧ GridScore 10000000 2056880696651507552693711478196688131228419832041974829185761280 20515532 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1534.1 s3_b17_l8_k272_1545.2 (by decide)
private theorem s3_b17_l8_k272_1547 : OddCensus 2262568766316658307963082626016356944351261815246172312104337408 128187008699653798152808890501902940708754334695255936494660 ∧ GridScore 10000000 2262568766316658307963082626016356944351261815246172312104337408 20515589 :=
  checked_bundle (m:=207) (d:=130) (J:=3) (z:=5) s3_b17_l8_k272_1532.1 s3_b17_l8_k272_1546.2 (by decide)
private theorem s3_b17_l8_k272_1548 : OddCensus 2468256835981809063232453773836025757474103798450369795022913536 133282876425773108258053229984315803227465616899887327914163 ∧ GridScore 10000000 2468256835981809063232453773836025757474103798450369795022913536 20515639 :=
  checked_bundle (m:=207) (d:=130) (J:=3) (z:=5) s3_b17_l8_k272_1533.1 s3_b17_l8_k272_1547.2 (by decide)
private theorem s3_b17_l8_k272_1549 : OddCensus 2673944905646959818501824921655694570596945781654567277941489664 152049543739443003750882246196295374663768439955475252213257 ∧ GridScore 10000000 2673944905646959818501824921655694570596945781654567277941489664 20515687 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1537.1 s3_b17_l8_k272_1548.2 (by decide)
private theorem s3_b17_l8_k272_1550 : OddCensus 2879632975312110573771196069475363383719787764858764760860065792 170907226640443861771679951985882088396945794429499182108099 ∧ GridScore 10000000 2879632975312110573771196069475363383719787764858764760860065792 20515733 :=
  checked_bundle (m:=204) (d:=128) (J:=3) (z:=5) s3_b17_l8_k272_1533.1 s3_b17_l8_k272_1549.2 (by decide)
private theorem s3_b17_l8_k272_1551 : OddCensus 3085321044977261329040567217295032196842629748062962243778641920 176657291824333400808820523609823863515851799075987490452900 ∧ GridScore 10000000 3085321044977261329040567217295032196842629748062962243778641920 20515774 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1539.1 s3_b17_l8_k272_1550.2 (by decide)
private theorem s3_b17_l8_k272_1552 : OddCensus 3291009114642412084309938365114701009965471731267159726697218048 189855108546631005069535809220439652324323650008883368751640 ∧ GridScore 10000000 3291009114642412084309938365114701009965471731267159726697218048 20515813 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1540.1 s3_b17_l8_k272_1551.2 (by decide)
private theorem s3_b17_l8_k272_1553 : OddCensus 3702385253972713594848680660754038636211155697675554692534370304 208867527352532989525801842473310478545493033545794008750078 ∧ GridScore 10000000 3702385253972713594848680660754038636211155697675554692534370304 20515884 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1541.1 s3_b17_l8_k272_1552.2 (by decide)
private theorem s3_b17_l8_k272_1554 : OddCensus 4113761393303015105387422956393376262456839664083949658371522560 236905406323846015053874146766580902574303412570139852863015 ∧ GridScore 10000000 4113761393303015105387422956393376262456839664083949658371522560 20515948 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1542.1 s3_b17_l8_k272_1553.2 (by decide)
private theorem s3_b17_l8_k272_1555 : OddCensus 4525137532633316615926165252032713888702523630492344624208674816 250100552045876683024521912682328810544775565760820981058301 ∧ GridScore 10000000 4525137532633316615926165252032713888702523630492344624208674816 20516004 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1545.1 s3_b17_l8_k272_1554.2 (by decide)
private theorem s3_b17_l8_k272_1556 : OddCensus 4936513671963618126464907547672051514948207596900739590045827072 264501598659224909618500869442217739530160527202074435417493 ∧ GridScore 10000000 4936513671963618126464907547672051514948207596900739590045827072 20516053 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1546.1 s3_b17_l8_k272_1555.2 (by decide)
private theorem s3_b17_l8_k272_1557 : OddCensus 5347889811293919637003649843311389141193891563309134555882979328 298197949492017241708962169386122299295663554679378359124653 ∧ GridScore 10000000 5347889811293919637003649843311389141193891563309134555882979328 20516100 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1545.1 s3_b17_l8_k272_1556.2 (by decide)
private theorem s3_b17_l8_k272_1558 : OddCensus 5759265950624221147542392138950726767439575529717529521720131584 322671000098999493604553085807666439946522644353273073262432 ∧ GridScore 10000000 5759265950624221147542392138950726767439575529717529521720131584 20516144 :=
  checked_bundle (m:=207) (d:=130) (J:=3) (z:=5) s3_b17_l8_k272_1543.1 s3_b17_l8_k272_1557.2 (by decide)
private theorem s3_b17_l8_k272_1559 : OddCensus 6170642089954522658081134434590064393685259496125924487557283840 342756719984261438167371956588360087255911032821693582280440 ∧ GridScore 10000000 6170642089954522658081134434590064393685259496125924487557283840 20516184 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1547.1 s3_b17_l8_k272_1558.2 (by decide)
private theorem s3_b17_l8_k272_1560 : OddCensus 6582018229284824168619876730229402019930943462534319453394436096 368990710330838817770214398415236699287886739310912630775745 ∧ GridScore 10000000 6582018229284824168619876730229402019930943462534319453394436096 20516222 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1548.1 s3_b17_l8_k272_1559.2 (by decide)
private theorem s3_b17_l8_k272_1561 : OddCensus 7404770507945427189697361321508077272422311395351109385068740608 396554300359068306981818177845662105470875296667428148468429 ∧ GridScore 10000000 7404770507945427189697361321508077272422311395351109385068740608 20516289 :=
  checked_bundle (m:=207) (d:=130) (J:=3) (z:=5) s3_b17_l8_k272_1546.1 s3_b17_l8_k272_1560.2 (by decide)
private theorem s3_b17_l8_k272_1562 : OddCensus 8227522786606030210774845912786752524913679328167899316743045120 451061070585141988372288765234063341973040325249879063298505 ∧ GridScore 10000000 8227522786606030210774845912786752524913679328167899316743045120 20516350 :=
  checked_bundle (m:=207) (d:=130) (J:=3) (z:=5) s3_b17_l8_k272_1547.1 s3_b17_l8_k272_1561.2 (by decide)
private theorem s3_b17_l8_k272_1563 : OddCensus 9050275065266633231852330504065427777405047260984689248417349632 498260515756540235175418439492982434545696621280154800026226 ∧ GridScore 10000000 9050275065266633231852330504065427777405047260984689248417349632 20516406 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1553.1 s3_b17_l8_k272_1562.2 (by decide)
private theorem s3_b17_l8_k272_1564 : OddCensus 9873027343927236252929815095344103029896415193801479180091654144 515866147948970590277524958058016833129377631271338127801887 ∧ GridScore 10000000 9873027343927236252929815095344103029896415193801479180091654144 20516454 :=
  checked_bundle (m:=209) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1546.1 s3_b17_l8_k272_1563.2 (by decide)
private theorem s3_b17_l8_k272_1565 : OddCensus 10695779622587839274007299686622778282387783126618269111765958656 584364522100596359551287208124610485003017255267059888875193 ∧ GridScore 10000000 10695779622587839274007299686622778282387783126618269111765958656 20516500 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1553.1 s3_b17_l8_k272_1564.2 (by decide)
private theorem s3_b17_l8_k272_1566 : OddCensus 11518531901248442295084784277901453534879151059435059043440263168 611841787550885740086542658956918755545030050428771970153486 ∧ GridScore 10000000 11518531901248442295084784277901453534879151059435059043440263168 20516541 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1555.1 s3_b17_l8_k272_1565.2 (by decide)
private theorem s3_b17_l8_k272_1567 : OddCensus 12341284179909045316162268869180128787370518992251848975114567680 651103768383042705383078487409240225559017922229773549899990 ∧ GridScore 10000000 12341284179909045316162268869180128787370518992251848975114567680 20516579 :=
  checked_bundle (m:=207) (d:=130) (J:=3) (z:=5) s3_b17_l8_k272_1552.1 s3_b17_l8_k272_1566.2 (by decide)
private theorem s3_b17_l8_k272_1568 : OddCensus 13164036458569648337239753460458804039861886925068638906788872192 716241053172585859870698788480991109103656732988773208013263 ∧ GridScore 10000000 13164036458569648337239753460458804039861886925068638906788872192 20516616 :=
  checked_bundle (m:=207) (d:=130) (J:=3) (z:=5) s3_b17_l8_k272_1553.1 s3_b17_l8_k272_1567.2 (by decide)
private theorem s3_b17_l8_k272_1569 : OddCensus 14809541015890854379394722643016154544844622790702218770137481216 756760482705010362078977981337174373946828025954814260176654 ∧ GridScore 10000000 14809541015890854379394722643016154544844622790702218770137481216 20516680 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1558.1 s3_b17_l8_k272_1568.2 (by decide)
private theorem s3_b17_l8_k272_1570 : OddCensus 16455045573212060421549691825573505049827358656335798633486090240 875428440037851497657043443199662622288243017846044015509004 ∧ GridScore 10000000 16455045573212060421549691825573505049827358656335798633486090240 20516740 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1560.1 s3_b17_l8_k272_1569.2 (by decide)
private theorem s3_b17_l8_k272_1571 : OddCensus 18100550130533266463704661008130855554810094521969378496834699264 920634521509517608089151050456932827949777152416516275737373 ∧ GridScore 10000000 18100550130533266463704661008130855554810094521969378496834699264 20516791 :=
  checked_bundle (m:=210) (d:=132) (J:=3) (z:=5) s3_b17_l8_k272_1557.1 s3_b17_l8_k272_1570.2 (by decide)
private theorem s3_b17_l8_k272_1572 : OddCensus 19746054687854472505859630190688206059792830387602958360183308288 945107572116499859984741966878476968600636242090410989875152 ∧ GridScore 10000000 19746054687854472505859630190688206059792830387602958360183308288 20516835 :=
  checked_bundle (m:=210) (d:=132) (J:=3) (z:=5) s3_b17_l8_k272_1558.1 s3_b17_l8_k272_1571.2 (by decide)
private theorem s3_b17_l8_k272_1573 : OddCensus 21391559245175678548014599373245556564775566253236538223531917312 1147229441347192352528930704884080153244472494581903801215883 ∧ GridScore 10000000 21391559245175678548014599373245556564775566253236538223531917312 20516880 :=
  checked_bundle (m:=205) (d:=129) (J:=3) (z:=5) s3_b17_l8_k272_1561.1 s3_b17_l8_k272_1572.2 (by decide)
private theorem s3_b17_l8_k272_1574 : OddCensus 23037063802496884590169568555802907069758302118870118086880526336 1219129173673443668763103045147081176401830150041384926462305 ∧ GridScore 10000000 23037063802496884590169568555802907069758302118870118086880526336 20516921 :=
  checked_bundle (m:=207) (d:=130) (J:=3) (z:=5) s3_b17_l8_k272_1559.1 s3_b17_l8_k272_1573.2 (by decide)
private theorem s3_b17_l8_k272_1575 : OddCensus 24682568359818090632324537738360257574741037984503697950229135360 1239348618958988704401566450607196723129886600607240105992257 ∧ GridScore 10000000 24682568359818090632324537738360257574741037984503697950229135360 20516957 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1564.1 s3_b17_l8_k272_1574.2 (by decide)
private theorem s3_b17_l8_k272_1576 : OddCensus 26328072917139296674479506920917608079723773850137277813577744384 1380195240211616285087732849928708364003577121536552064884600 ∧ GridScore 10000000 26328072917139296674479506920917608079723773850137277813577744384 20516992 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1565.1 s3_b17_l8_k272_1575.2 (by decide)
private theorem s3_b17_l8_k272_1577 : OddCensus 29619082031781708758789445286032309089689245581404437540274962432 1480020752762907477035392450015934623545640813631854343981930 ∧ GridScore 10000000 29619082031781708758789445286032309089689245581404437540274962432 20517055 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1566.1 s3_b17_l8_k272_1576.2 (by decide)
private theorem s3_b17_l8_k272_1578 : OddCensus 32910091146424120843099383651147010099654717312671597266972180480 1726971930447203544128049613565677363858124176381170733506032 ∧ GridScore 10000000 32910091146424120843099383651147010099654717312671597266972180480 20517114 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1568.1 s3_b17_l8_k272_1577.2 (by decide)
private theorem s3_b17_l8_k272_1579 : OddCensus 36201100261066532927409322016261711109620189043938756993669398528 1829237666135597092311664970266231542311244450741335722100633 ∧ GridScore 10000000 36201100261066532927409322016261711109620189043938756993669398528 20517165 :=
  checked_bundle (m:=210) (d:=132) (J:=3) (z:=5) s3_b17_l8_k272_1565.1 s3_b17_l8_k272_1578.2 (by decide)
private theorem s3_b17_l8_k272_1580 : OddCensus 39492109375708945011719260381376412119585660775205916720366616576 1856714931585886472846920421098539812853257245903047803378926 ∧ GridScore 10000000 39492109375708945011719260381376412119585660775205916720366616576 20517208 :=
  checked_bundle (m:=210) (d:=132) (J:=3) (z:=5) s3_b17_l8_k272_1566.1 s3_b17_l8_k272_1579.2 (by decide)
private theorem s3_b17_l8_k272_1581 : OddCensus 42783118490351357096029198746491113129551132506473076447063834624 2220758387188142537996118472561291038704448183543274592506290 ∧ GridScore 10000000 42783118490351357096029198746491113129551132506473076447063834624 20517252 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1571.1 s3_b17_l8_k272_1580.2 (by decide)
private theorem s3_b17_l8_k272_1582 : OddCensus 46074127604993769180339137111605814139516604237740236173761052672 2295251216428552024924829886300374618950744194154730034299076 ∧ GridScore 10000000 46074127604993769180339137111605814139516604237740236173761052672 20517291 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1571.1 s3_b17_l8_k272_1581.2 (by decide)
private theorem s3_b17_l8_k272_1583 : OddCensus 49365136719636181264649075476720515149482075969007395900458270720 2392072514136536088232824951976836748601654180762214946255892 ∧ GridScore 10000000 49365136719636181264649075476720515149482075969007395900458270720 20517326 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1572.1 s3_b17_l8_k272_1582.2 (by decide)
private theorem s3_b17_l8_k272_1584 : OddCensus 52656145834278593348959013841835216159447547700274555627155488768 2682688234447144640220296295155165283449611027763846118250129 ∧ GridScore 10000000 52656145834278593348959013841835216159447547700274555627155488768 20517360 :=
  checked_bundle (m:=211) (d:=133) (J:=3) (z:=5) s3_b17_l8_k272_1574.1 s3_b17_l8_k272_1583.2 (by decide)
private theorem s3_b17_l8_k272_1585 : OddCensus 59238164063563417517578890572064618179378491162808875080549924864 2787944237562018707229717693669364413912117945627930025575533 ∧ GridScore 10000000 59238164063563417517578890572064618179378491162808875080549924864 20517419 :=
  checked_bundle (m:=210) (d:=132) (J:=3) (z:=5) s3_b17_l8_k272_1571.1 s3_b17_l8_k272_1584.2 (by decide)
private theorem s3_b17_l8_k272_1586 : OddCensus 65820182292848241686198767302294020199309434625343194533944360960 3123635574177751142315403050626313818890033834170393698019672 ∧ GridScore 10000000 65820182292848241686198767302294020199309434625343194533944360960 20517472 :=
  checked_bundle (m:=210) (d:=132) (J:=3) (z:=5) s3_b17_l8_k272_1572.1 s3_b17_l8_k272_1585.2 (by decide)
private theorem s3_b17_l8_k272_1587 : OddCensus 72402200522133065854818644032523422219240378087877513987338797056 3549271501092617531381932086344918102753522064918188044336274 ∧ GridScore 10000000 72402200522133065854818644032523422219240378087877513987338797056 20517522 :=
  checked_bundle (m:=212) (d:=133) (J:=3) (z:=5) s3_b17_l8_k272_1570.1 s3_b17_l8_k272_1586.2 (by decide)
private theorem s3_b17_l8_k272_1588 : OddCensus 78984218751417890023438520762752824239171321550411833440733233152 3594477582564283641814039693602188308415056199488660304564643 ∧ GridScore 10000000 78984218751417890023438520762752824239171321550411833440733233152 20517564 :=
  checked_bundle (m:=212) (d:=133) (J:=3) (z:=5) s3_b17_l8_k272_1571.1 s3_b17_l8_k272_1587.2 (by decide)
private theorem s3_b17_l8_k272_1589 : OddCensus 85566236980702714192058397492982226259102265012946152894127669248 4181159814290367933798582814747355742947088311353672689641840 ∧ GridScore 10000000 85566236980702714192058397492982226259102265012946152894127669248 20517605 :=
  checked_bundle (m:=210) (d:=132) (J:=3) (z:=5) s3_b17_l8_k272_1576.1 s3_b17_l8_k272_1588.2 (by decide)
private theorem s3_b17_l8_k272_1590 : OddCensus 92148255209987538360678274223211628279033208475480472347522105344 4576326473834258250466715377468949533066933420539897995250290 ∧ GridScore 10000000 92148255209987538360678274223211628279033208475480472347522105344 20517644 :=
  checked_bundle (m:=208) (d:=131) (J:=3) (z:=5) s3_b17_l8_k272_1579.1 s3_b17_l8_k272_1589.2 (by decide)
private theorem s3_b17_l8_k272_1591 : OddCensus 98730273439272362529298150953441030298964151938014791800916541440 4592203612850409308936336855369987266816208802317543927045530 ∧ GridScore 10000000 98730273439272362529298150953441030298964151938014791800916541440 20517678 :=
  checked_bundle (m:=210) (d:=132) (J:=3) (z:=5) s3_b17_l8_k272_1577.1 s3_b17_l8_k272_1590.2 (by decide)
private theorem s3_b17_l8_k272_1592 : OddCensus 105312291668557186697918027683670432318895095400549111254310977536 5150373076543455559219088459455135271455748963935429274875992 ∧ GridScore 10000000 105312291668557186697918027683670432318895095400549111254310977536 20517711 :=
  checked_bundle (m:=210) (d:=132) (J:=3) (z:=5) s3_b17_l8_k272_1578.1 s3_b17_l8_k272_1591.2 (by decide)
private theorem s3_b17_l8_k272_1593 : OddCensus 118476328127126835035157781144129236358756982325617750161099849728 5563857098240599290592798256691094714235926037164163221776953 ∧ GridScore 10000000 118476328127126835035157781144129236358756982325617750161099849728 20517770 :=
  checked_bundle (m:=210) (d:=132) (J:=3) (z:=5) s3_b17_l8_k272_1579.1 s3_b17_l8_k272_1592.2 (by decide)
private theorem s3_b17_l8_k272_1594 : OddCensus 131640364585696483372397534604588040398618869250686389067888721920 6202915379367320973963168610354893997023606660313672806413789 ∧ GridScore 10000000 131640364585696483372397534604588040398618869250686389067888721920 20517823 :=
  checked_bundle (m:=211) (d:=133) (J:=3) (z:=5) s3_b17_l8_k272_1585.1 s3_b17_l8_k272_1593.2 (by decide)
private theorem s3_b17_l8_k272_1595 : OddCensus 144804401044266131709637288065046844438480756175755027974677594112 6591507123244261048553742534302313799803299499877717979890488 ∧ GridScore 10000000 144804401044266131709637288065046844438480756175755027974677594112 20517869 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1583.1 s3_b17_l8_k272_1594.2 (by decide)
private theorem s3_b17_l8_k272_1596 : OddCensus 157968437502835780046877041525505648478342643100823666881466466304 6882122843554869600541213877480642334651256346879349151884725 ∧ GridScore 10000000 157968437502835780046877041525505648478342643100823666881466466304 20517909 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1584.1 s3_b17_l8_k272_1595.2 (by decide)
private theorem s3_b17_l8_k272_1597 : OddCensus 171132473961405428384116794985964452518204530025892305788255338496 7985154764885386556185619443626440629558398832656043879928115 ∧ GridScore 10000000 171132473961405428384116794985964452518204530025892305788255338496 20517948 :=
  checked_bundle (m:=211) (d:=133) (J:=3) (z:=5) s3_b17_l8_k272_1588.1 s3_b17_l8_k272_1596.2 (by decide)
private theorem s3_b17_l8_k272_1598 : OddCensus 184296510419975076721356548446423256558066416950960944695044210688 8701091671728272187841512063842064436126197124130740233396373 ∧ GridScore 10000000 184296510419975076721356548446423256558066416950960944695044210688 20517985 :=
  checked_bundle (m:=210) (d:=132) (J:=3) (z:=5) s3_b17_l8_k272_1585.1 s3_b17_l8_k272_1597.2 (by decide)
private theorem s3_b17_l8_k272_1599 : OddCensus 197460546878544725058596301906882060597928303876029583601833082880 9012309957737022371031606504377469700453253922999309191702733 ∧ GridScore 10000000 197460546878544725058596301906882060597928303876029583601833082880 20518018 :=
  checked_bundle (m:=210) (d:=132) (J:=3) (z:=5) s3_b17_l8_k272_1585.1 s3_b17_l8_k272_1598.2 (by decide)
private theorem s3_b17_l8_k272_1600 : OddCensus 210624583337114373395836055367340864637790190801098222508621955072 9848423414754204971863308459833133679555990043591442594788168 ∧ GridScore 10000000 210624583337114373395836055367340864637790190801098222508621955072 20518050 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1587.1 s3_b17_l8_k272_1599.2 (by decide)
private theorem s3_b17_l8_k272_1601 : OddCensus 236952656254253670070315562288258472717513964651235500322199699456 10704217417611442741394962224590931724845448168980278204731939 ∧ GridScore 10000000 236952656254253670070315562288258472717513964651235500322199699456 20518107 :=
  checked_bundle (m:=212) (d:=133) (J:=3) (z:=5) s3_b17_l8_k272_1584.1 s3_b17_l8_k272_1600.2 (by decide)
private theorem s3_b17_l8_k272_1602 : OddCensus 263280729171392966744795069209176080797237738501372778135777443840 11997371304800538587946589588058130445245589768940022178836363 ∧ GridScore 10000000 263280729171392966744795069209176080797237738501372778135777443840 20518158 :=
  checked_bundle (m:=210) (d:=132) (J:=3) (z:=5) s3_b17_l8_k272_1588.1 s3_b17_l8_k272_1601.2 (by decide)
private theorem s3_b17_l8_k272_1603 : OddCensus 289608802088532263419274576130093688876961512351510055949355188224 12991072831065859229578172020020941369219499440548549994314722 ∧ GridScore 10000000 289608802088532263419274576130093688876961512351510055949355188224 20518203 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1591.1 s3_b17_l8_k272_1602.2 (by decide)
private theorem s3_b17_l8_k272_1604 : OddCensus 315936875005671560093754083051011296956685286201647333762932932608 13461018991004634162093797709111573794521493858621228225038077 ∧ GridScore 10000000 315936875005671560093754083051011296956685286201647333762932932608 20518242 :=
  checked_bundle (m:=214) (d:=135) (J:=3) (z:=5) s3_b17_l8_k272_1596.1 s3_b17_l8_k272_1603.2 (by decide)
private theorem s3_b17_l8_k272_1605 : OddCensus 342264947922810856768233589971928905036409060051784611576510676992 15626771357310730793576038587755837970508811911313308434287358 ∧ GridScore 10000000 342264947922810856768233589971928905036409060051784611576510676992 20518281 :=
  checked_bundle (m:=212) (d:=133) (J:=3) (z:=5) s3_b17_l8_k272_1588.1 s3_b17_l8_k272_1604.2 (by decide)
private theorem s3_b17_l8_k272_1606 : OddCensus 368593020839950153442713096892846513116132833901921889390088421376 16701501902136633374765462566168586625027719958102430390500279 ∧ GridScore 10000000 368593020839950153442713096892846513116132833901921889390088421376 20518316 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1594.1 s3_b17_l8_k272_1605.2 (by decide)
private theorem s3_b17_l8_k272_1607 : OddCensus 394921093757089450117192603813764121195856607752059167203666165760 17945541779108088419091158593195226935393328655900618139386640 ∧ GridScore 10000000 394921093757089450117192603813764121195856607752059167203666165760 20518349 :=
  checked_bundle (m:=212) (d:=133) (J:=3) (z:=5) s3_b17_l8_k272_1590.1 s3_b17_l8_k272_1606.2 (by decide)
private theorem s3_b17_l8_k272_1608 : OddCensus 421249166674228746791672110734681729275580381602196445017243910144 19127205583378368245240143687312483618801672765415651008664609 ∧ GridScore 10000000 421249166674228746791672110734681729275580381602196445017243910144 20518380 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1595.1 s3_b17_l8_k272_1607.2 (by decide)
private theorem s3_b17_l8_k272_1609 : OddCensus 473905312508507340140631124576516945435027929302471000644399398912 19480426670878044481503966624457073488256192304225858252788513 ∧ GridScore 10000000 473905312508507340140631124576516945435027929302471000644399398912 20518432 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1596.1 s3_b17_l8_k272_1608.2 (by decide)
private theorem s3_b17_l8_k272_1610 : OddCensus 526561458342785933489590138418352161594475477002745556271554887680 23399112803605309548964723601981234115331955741035000851117459 ∧ GridScore 10000000 526561458342785933489590138418352161594475477002745556271554887680 20518482 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1598.1 s3_b17_l8_k272_1609.2 (by decide)
private theorem s3_b17_l8_k272_1611 : OddCensus 579217604177064526838549152260187377753923024703020111898710376448 24641198834456653657004489461300403994946444248653694878099704 ∧ GridScore 10000000 579217604177064526838549152260187377753923024703020111898710376448 20518525 :=
  checked_bundle (m:=215) (d:=135) (J:=3) (z:=5) s3_b17_l8_k272_1595.1 s3_b17_l8_k272_1610.2 (by decide)
private theorem s3_b17_l8_k272_1612 : OddCensus 631873750011343120187508166102022593913370572403294667525865865216 24931814554767262208991960804478732529794401095655326050093941 ∧ GridScore 10000000 631873750011343120187508166102022593913370572403294667525865865216 20518561 :=
  checked_bundle (m:=215) (d:=135) (J:=3) (z:=5) s3_b17_l8_k272_1596.1 s3_b17_l8_k272_1611.2 (by decide)
private theorem s3_b17_l8_k272_1613 : OddCensus 684529895845621713536467179943857810072818120103569223153021353984 29601673158596205062839091345055578455252852105000041856087621 ∧ GridScore 10000000 684529895845621713536467179943857810072818120103569223153021353984 20518598 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1601.1 s3_b17_l8_k272_1612.2 (by decide)
private theorem s3_b17_l8_k272_1614 : OddCensus 737186041679900306885426193785693026232265667803843778780176842752 32931938983150095705274825905719254366647253672708961274879676 ∧ GridScore 10000000 737186041679900306885426193785693026232265667803843778780176842752 20518633 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1602.1 s3_b17_l8_k272_1613.2 (by decide)
private theorem s3_b17_l8_k272_1615 : OddCensus 789842187514178900234385207627528242391713215504118334407332331520 32994544350339163389551177499685515701253816364517537347009343 ∧ GridScore 10000000 789842187514178900234385207627528242391713215504118334407332331520 20518663 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1602.1 s3_b17_l8_k272_1614.2 (by decide)
private theorem s3_b17_l8_k272_1616 : OddCensus 842498333348457493583344221469363458551160763204392890034487820288 36087963181158346511343218722811065150828548695683816679305000 ∧ GridScore 10000000 842498333348457493583344221469363458551160763204392890034487820288 20518692 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1603.1 s3_b17_l8_k272_1615.2 (by decide)
private theorem s3_b17_l8_k272_1617 : OddCensus 947810625017014680281262249153033890870055858604942001288798797824 38657626645650983924019303203064436101731365773314246426845653 ∧ GridScore 10000000 947810625017014680281262249153033890870055858604942001288798797824 20518743 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1604.1 s3_b17_l8_k272_1616.2 (by decide)
private theorem s3_b17_l8_k272_1618 : OddCensus 1053122916685571866979180276836704323188950954005491112543109775360 45810065235144424095237585542025700727305097104117978470019074 ∧ GridScore 10000000 1053122916685571866979180276836704323188950954005491112543109775360 20518792 :=
  checked_bundle (m:=211) (d:=133) (J:=3) (z:=5) s3_b17_l8_k272_1609.1 s3_b17_l8_k272_1617.2 (by decide)
private theorem s3_b17_l8_k272_1619 : OddCensus 1158435208354129053677098304520374755507846049406040223797420752896 47810919423903332857263940254404483467330334220194090466776185 ∧ GridScore 10000000 1158435208354129053677098304520374755507846049406040223797420752896 20518834 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1609.1 s3_b17_l8_k272_1618.2 (by decide)
private theorem s3_b17_l8_k272_1620 : OddCensus 1263747500022686240375016332204045187826741144806589335051731730432 47810919423903332857263940254404483467330334220194090466776185 ∧ GridScore 10000000 1263747500022686240375016332204045187826741144806589335051731730432 20518869 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1609.1 s3_b17_l8_k272_1619.2 (by decide)
private theorem s3_b17_l8_k272_1621 : OddCensus 1369059791691243427072934359887715620145636240207138446306042707968 57212732785658501440115873271420105614464437484456809483370210 ∧ GridScore 10000000 1369059791691243427072934359887715620145636240207138446306042707968 20518904 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1609.1 s3_b17_l8_k272_1620.2 (by decide)
private theorem s3_b17_l8_k272_1622 : OddCensus 1474372083359800613770852387571386052464531335607687557560353685504 61825731180167614895892329883663812112885581830042372636023319 ∧ GridScore 10000000 1474372083359800613770852387571386052464531335607687557560353685504 20518937 :=
  checked_bundle (m:=215) (d:=135) (J:=3) (z:=5) s3_b17_l8_k272_1606.1 s3_b17_l8_k272_1621.2 (by decide)
private theorem s3_b17_l8_k272_1623 : OddCensus 1579684375028357800468770415255056484783426431008236668814664663040 65393458894682559152173899425236004627348408932190031187463419 ∧ GridScore 10000000 1579684375028357800468770415255056484783426431008236668814664663040 20518967 :=
  checked_bundle (m:=213) (d:=134) (J:=3) (z:=5) s3_b17_l8_k272_1610.1 s3_b17_l8_k272_1622.2 (by decide)
private theorem s3_b17_l8_k272_1624 : OddCensus 1684996666696914987166688442938726917102321526408785780068975640576 67427553684305194772631921249399847498405613969607674371075449 ∧ GridScore 10000000 1684996666696914987166688442938726917102321526408785780068975640576 20518994 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1612.1 s3_b17_l8_k272_1623.2 (by decide)
private theorem s3_b17_l8_k272_1625 : OddCensus 1895621250034029360562524498306067781740111717209884002577597595648 73629501804515222306856207405451344073685626550553788947416161 ∧ GridScore 10000000 1895621250034029360562524498306067781740111717209884002577597595648 20519043 :=
  checked_bundle (m:=215) (d:=135) (J:=3) (z:=5) s3_b17_l8_k272_1609.1 s3_b17_l8_k272_1624.2 (by decide)
private theorem s3_b17_l8_k272_1626 : OddCensus 2106245833371143733958360553673408646377901908010982225086219550720 86573033792848683678542337846474549798332962361750919994849715 ∧ GridScore 10000000 2106245833371143733958360553673408646377901908010982225086219550720 20519089 :=
  checked_bundle (m:=215) (d:=135) (J:=3) (z:=5) s3_b17_l8_k272_1610.1 s3_b17_l8_k272_1625.2 (by decide)
private theorem s3_b17_l8_k272_1627 : OddCensus 2316870416708258107354196609040749511015692098812080447594841505792 95318612151701560675539250462959256059879649605250710854820997 ∧ GridScore 10000000 2316870416708258107354196609040749511015692098812080447594841505792 20519131 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1617.1 s3_b17_l8_k272_1626.2 (by decide)
private theorem s3_b17_l8_k272_1628 : OddCensus 2527495000045372480750032664408090375653482289613178670103463460864 95318612151701560675539250462959256059879649605250710854820997 ∧ GridScore 10000000 2527495000045372480750032664408090375653482289613178670103463460864 20519166 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1617.1 s3_b17_l8_k272_1627.2 (by decide)
private theorem s3_b17_l8_k272_1629 : OddCensus 2738119583382486854145868719775431240291272480414276892612085415936 110825285859051971800867452516546984333397003474491937898029093 ∧ GridScore 10000000 2738119583382486854145868719775431240291272480414276892612085415936 20519200 :=
  checked_bundle (m:=215) (d:=135) (J:=3) (z:=5) s3_b17_l8_k272_1613.1 s3_b17_l8_k272_1628.2 (by decide)
private theorem s3_b17_l8_k272_1630 : OddCensus 2948744166719601227541704775142772104929062671215375115120707371008 118637151306466553796663874329273008415015689010114671001745365 ∧ GridScore 10000000 2948744166719601227541704775142772104929062671215375115120707371008 20519231 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1619.1 s3_b17_l8_k272_1629.2 (by decide)
private theorem s3_b17_l8_k272_1631 : OddCensus 3159368750056715600937540830510112969566852862016473337629329326080 123243002906401126431804912134675966676969540108397421838055423 ∧ GridScore 10000000 3159368750056715600937540830510112969566852862016473337629329326080 20519259 :=
  checked_bundle (m:=215) (d:=135) (J:=3) (z:=5) s3_b17_l8_k272_1615.1 s3_b17_l8_k272_1630.2 (by decide)
private theorem s3_b17_l8_k272_1632 : OddCensus 3369993333393829974333376885877453834204643052817571560137951281152 132381120310759507040152295148271042332139386212907429811056745 ∧ GridScore 10000000 3369993333393829974333376885877453834204643052817571560137951281152 20519286 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1620.1 s3_b17_l8_k272_1631.2 (by decide)
private theorem s3_b17_l8_k272_1633 : OddCensus 3791242500068058721125048996612135563480223434419768005155195191296 146817209439243480023172250773506042050108007577947069277986335 ∧ GridScore 10000000 3791242500068058721125048996612135563480223434419768005155195191296 20519335 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1622.1 s3_b17_l8_k272_1632.2 (by decide)
private theorem s3_b17_l8_k272_1634 : OddCensus 4212491666742287467916721107346817292755803816021964450172439101440 164550183530271068467333807130051939554107905638078843936420271 ∧ GridScore 10000000 4212491666742287467916721107346817292755803816021964450172439101440 20519379 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1623.1 s3_b17_l8_k272_1633.2 (by decide)
private theorem s3_b17_l8_k272_1635 : OddCensus 4633740833416516214708393218081499022031384197624160895189683011584 179045973098875255026719949915552655993711657165084282153706632 ∧ GridScore 10000000 4633740833416516214708393218081499022031384197624160895189683011584 20519418 :=
  checked_bundle (m:=218) (d:=137) (J:=3) (z:=5) s3_b17_l8_k272_1621.1 s3_b17_l8_k272_1634.2 (by decide)
private theorem s3_b17_l8_k272_1636 : OddCensus 5054990000090744961500065328816180751306964579226357340206926921728 183658971493384368482496406527796362492132801510669845306359741 ∧ GridScore 10000000 5054990000090744961500065328816180751306964579226357340206926921728 20519452 :=
  checked_bundle (m:=218) (d:=137) (J:=3) (z:=5) s3_b17_l8_k272_1622.1 s3_b17_l8_k272_1635.2 (by decide)
private theorem s3_b17_l8_k272_1637 : OddCensus 5476239166764973708291737439550862480582544960828553785224170831872 214060251181462481369462219181237894704166600983607964957794239 ∧ GridScore 10000000 5476239166764973708291737439550862480582544960828553785224170831872 20519485 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1626.1 s3_b17_l8_k272_1636.2 (by decide)
private theorem s3_b17_l8_k272_1638 : OddCensus 5897488333439202455083409550285544209858125342430750230241414742016 233297802436685344676174425690145668966745456943414153169010871 ∧ GridScore 10000000 5897488333439202455083409550285544209858125342430750230241414742016 20519516 :=
  checked_bundle (m:=215) (d:=135) (J:=3) (z:=5) s3_b17_l8_k272_1622.1 s3_b17_l8_k272_1637.2 (by decide)
private theorem s3_b17_l8_k272_1639 : OddCensus 6318737500113431201875081661020225939133705724032946675258658652160 236971075916828002554339118612696305955250359185091871924759357 ∧ GridScore 10000000 6318737500113431201875081661020225939133705724032946675258658652160 20519543 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1628.1 s3_b17_l8_k272_1638.2 (by decide)
private theorem s3_b17_l8_k272_1640 : OddCensus 6739986666787659948666753771754907668409286105635143120275902562304 251136322293340646742219105427670010944787430143075988031753193 ∧ GridScore 10000000 6739986666787659948666753771754907668409286105635143120275902562304 20519568 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1628.1 s3_b17_l8_k272_1639.2 (by decide)
private theorem s3_b17_l8_k272_1641 : OddCensus 7582485000136117442250097993224271126960446868839536010310390382592 288620107824618284051223716108957468289460540505924064285671397 ∧ GridScore 10000000 7582485000136117442250097993224271126960446868839536010310390382592 20519616 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1630.1 s3_b17_l8_k272_1640.2 (by decide)
private theorem s3_b17_l8_k272_1642 : OddCensus 8424983333484574935833442214693634585511607632043928900344878202880 321135174805358454117733161548332165458075159764983690038286671 ∧ GridScore 10000000 8424983333484574935833442214693634585511607632043928900344878202880 20519659 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1631.1 s3_b17_l8_k272_1641.2 (by decide)
private theorem s3_b17_l8_k272_1643 : OddCensus 9267481666833032429416786436162998044062768395248321790379366023168 354491766485485478974075605804812085091891442835746883238701937 ∧ GridScore 10000000 9267481666833032429416786436162998044062768395248321790379366023168 20519698 :=
  checked_bundle (m:=218) (d:=137) (J:=3) (z:=5) s3_b17_l8_k272_1629.1 s3_b17_l8_k272_1642.2 (by decide)
private theorem s3_b17_l8_k272_1644 : OddCensus 10109980000181489923000130657632361502613929158452714680413853843456 355661657474750013105351753748895566644476500041769281458096945 ∧ GridScore 10000000 10109980000181489923000130657632361502613929158452714680413853843456 20519730 :=
  checked_bundle (m:=219) (d:=138) (J:=3) (z:=5) s3_b17_l8_k272_1634.1 s3_b17_l8_k272_1643.2 (by decide)
private theorem s3_b17_l8_k272_1645 : OddCensus 10952478333529947416583474879101724961165089921657107570448341663744 419103340935278972904782003803602958293361809126601576564626863 ∧ GridScore 10000000 10952478333529947416583474879101724961165089921657107570448341663744 20519762 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1634.1 s3_b17_l8_k272_1644.2 (by decide)
private theorem s3_b17_l8_k272_1646 : OddCensus 11794976666878404910166819100571088419716250684861500460482829484032 436964221093801391006662486758602418280257435414476111486897800 ∧ GridScore 10000000 11794976666878404910166819100571088419716250684861500460482829484032 20519791 :=
  checked_bundle (m:=218) (d:=137) (J:=3) (z:=5) s3_b17_l8_k272_1632.1 s3_b17_l8_k272_1645.2 (by decide)
private theorem s3_b17_l8_k272_1647 : OddCensus 12637475000226862403750163322040451878267411448065893350517317304320 466963899023637252240096142827270462282874220670352167446236461 ∧ GridScore 10000000 12637475000226862403750163322040451878267411448065893350517317304320 20519818 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1636.1 s3_b17_l8_k272_1646.2 (by decide)
private theorem s3_b17_l8_k272_1648 : OddCensus 13479973333575319897333507543509815336818572211270286240551805124608 494873114404442849671464550461242201189534988831129042362541677 ∧ GridScore 10000000 13479973333575319897333507543509815336818572211270286240551805124608 20519843 :=
  checked_bundle (m:=216) (d:=136) (J:=3) (z:=5) s3_b17_l8_k272_1636.1 s3_b17_l8_k272_1647.2 (by decide)
private theorem s3_b17_l8_k272_1649 : OddCensus 15164970000272234884500195986448542253920893737679072020620780765184 530049904469921329227146037062449590691849564679961261947429537 ∧ GridScore 10000000 15164970000272234884500195986448542253920893737679072020620780765184 20519887 :=
  checked_bundle (m:=218) (d:=137) (J:=3) (z:=5) s3_b17_l8_k272_1634.1 s3_b17_l8_k272_1648.2 (by decide)
private theorem s3_b17_l8_k272_1650 : OddCensus 16849966666969149871666884429387269171023215264087857800689756405760 610075312589643006035610674782260288819498070392865999652537218 ∧ GridScore 10000000 16849966666969149871666884429387269171023215264087857800689756405760 20519928 :=
  checked_bundle (m:=218) (d:=137) (J:=3) (z:=5) s3_b17_l8_k272_1636.1 s3_b17_l8_k272_1649.2 (by decide)
private theorem s3_b17_l8_k272_1651 : OddCensus 18534963333666064858833572872325996088125536790496643580758732046336 687794621386694959425135775414182310546399517037053175250191581 ∧ GridScore 10000000 18534963333666064858833572872325996088125536790496643580758732046336 20519966 :=
  checked_bundle (m:=220) (d:=138) (J:=3) (z:=5) s3_b17_l8_k272_1634.1 s3_b17_l8_k272_1650.2 (by decide)
private theorem s3_b17_l8_k272_1652 : OddCensus 20219960000362979846000261315264723005227858316905429360827707686912 687794621386694959425135775414182310546399517037053175250191581 ∧ GridScore 10000000 20219960000362979846000261315264723005227858316905429360827707686912 20519997 :=
  checked_bundle (m:=220) (d:=138) (J:=3) (z:=5) s3_b17_l8_k272_1634.1 s3_b17_l8_k272_1651.2 (by decide)
private theorem s3_b17_l8_k272_1653 : OddCensus 21904956667059894833166949758203449922330179843314215140896683327488 785220657326303393694057463511292782661862847747915498941273256 ∧ GridScore 10000000 21904956667059894833166949758203449922330179843314215140896683327488 20520027 :=
  checked_bundle (m:=218) (d:=137) (J:=3) (z:=5) s3_b17_l8_k272_1639.1 s3_b17_l8_k272_1652.2 (by decide)
private theorem s3_b17_l8_k272_1654 : OddCensus 23589953333756809820333638201142176839432501369723000920965658968064 833440342335947374700396620296004634370397986050995375262288630 ∧ GridScore 10000000 23589953333756809820333638201142176839432501369723000920965658968064 20520055 :=
  checked_bundle (m:=219) (d:=138) (J:=3) (z:=5) s3_b17_l8_k272_1644.1 s3_b17_l8_k272_1653.2 (by decide)
private theorem s3_b17_l8_k272_1655 : OddCensus 25274950000453724807500326644080903756534822896131786701034634608640 897786309390702051984244099329620220185696638909061427637353507 ∧ GridScore 10000000 25274950000453724807500326644080903756534822896131786701034634608640 20520081 :=
  checked_bundle (m:=218) (d:=137) (J:=3) (z:=5) s3_b17_l8_k272_1641.1 s3_b17_l8_k272_1654.2 (by decide)
private theorem s3_b17_l8_k272_1656 : OddCensus 26959946667150639794667015087019630673637144422540572481103610249216 958702929547310428777546137651686495375320248749375163972521718 ∧ GridScore 10000000 26959946667150639794667015087019630673637144422540572481103610249216 20520105 :=
  checked_bundle (m:=218) (d:=137) (J:=3) (z:=5) s3_b17_l8_k272_1641.1 s3_b17_l8_k272_1655.2 (by decide)
private theorem s3_b17_l8_k272_1657 : OddCensus 30329940000544469769000391972897084507841787475358144041241561530368 1040298320857074086154149982683801343553980003881423480011266483 ∧ GridScore 10000000 30329940000544469769000391972897084507841787475358144041241561530368 20520148 :=
  checked_bundle (m:=219) (d:=138) (J:=3) (z:=5) s3_b17_l8_k272_1647.1 s3_b17_l8_k272_1656.2 (by decide)
private theorem s3_b17_l8_k272_1658 : OddCensus 33699933333938299743333768858774538342046430528175715601379512811520 1198940063275597635460208850228402285508139645092877793273297896 ∧ GridScore 10000000 33699933333938299743333768858774538342046430528175715601379512811520 20520188 :=
  checked_bundle (m:=219) (d:=138) (J:=3) (z:=5) s3_b17_l8_k272_1649.1 s3_b17_l8_k272_1657.2 (by decide)
private theorem s3_b17_l8_k272_1659 : OddCensus 37069926667332129717667145744651992176251073580993287161517464092672 1259255827622178040645457506221294927686102440588300480984671866 ∧ GridScore 10000000 37069926667332129717667145744651992176251073580993287161517464092672 20520222 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1646.1 s3_b17_l8_k272_1658.2 (by decide)
private theorem s3_b17_l8_k272_1660 : OddCensus 40439920000725959692000522630529446010455716633810858721655415373824 1289255505552013901878891162289962971688719225844176536944010527 ∧ GridScore 10000000 40439920000725959692000522630529446010455716633810858721655415373824 20520251 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1647.1 s3_b17_l8_k272_1659.2 (by decide)
private theorem s3_b17_l8_k272_1661 : OddCensus 43809913334119789666333899516406899844660359686628430281793366654976 1547796254136850210296216535198978632453058191853660144097736614 ∧ GridScore 10000000 43809913334119789666333899516406899844660359686628430281793366654976 20520281 :=
  checked_bundle (m:=219) (d:=138) (J:=3) (z:=5) s3_b17_l8_k272_1651.1 s3_b17_l8_k272_1660.2 (by decide)
private theorem s3_b17_l8_k272_1662 : OddCensus 47179906667513619640667276402284353678865002739446001841931317936128 1640517196400780751592906105503656076122330945636835896627663297 ∧ GridScore 10000000 47179906667513619640667276402284353678865002739446001841931317936128 20520308 :=
  checked_bundle (m:=219) (d:=138) (J:=3) (z:=5) s3_b17_l8_k272_1652.1 s3_b17_l8_k272_1661.2 (by decide)
private theorem s3_b17_l8_k272_1663 : OddCensus 50549900000907449615000653288161807513069645792263573402069269217280 1740778027048698116884147196605510918113705819766367686549656626 ∧ GridScore 10000000 50549900000907449615000653288161807513069645792263573402069269217280 20520333 :=
  checked_bundle (m:=219) (d:=138) (J:=3) (z:=5) s3_b17_l8_k272_1653.1 s3_b17_l8_k272_1662.2 (by decide)
private theorem s3_b17_l8_k272_1664 : OddCensus 53919893334301279589334030174039261347274288845081144962207220498432 1843512722382207980493803203976299052928265578153602553899198317 ∧ GridScore 10000000 53919893334301279589334030174039261347274288845081144962207220498432 20520356 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1650.1 s3_b17_l8_k272_1663.2 (by decide)
private theorem s3_b17_l8_k272_1665 : OddCensus 60659880001088939538000783945794169015683574950716288082483123060736 2036697212592908925113502047679661575259749054867275161387550391 ∧ GridScore 10000000 60659880001088939538000783945794169015683574950716288082483123060736 20520398 :=
  checked_bundle (m:=220) (d:=138) (J:=3) (z:=5) s3_b17_l8_k272_1647.1 s3_b17_l8_k272_1664.2 (by decide)
private theorem s3_b17_l8_k272_1666 : OddCensus 67399866667876599486667537717549076684092861056351431202759025623040 2332543365615121132844290810109971740666236982725524056299733278 ∧ GridScore 10000000 67399866667876599486667537717549076684092861056351431202759025623040 20520437 :=
  checked_bundle (m:=218) (d:=137) (J:=3) (z:=5) s3_b17_l8_k272_1652.1 s3_b17_l8_k272_1665.2 (by decide)
private theorem s3_b17_l8_k272_1667 : OddCensus 74139853334664259435334291489303984352502147161986574323034928185344 2478023555392700673977986659221389653182087996398644114257836762 ∧ GridScore 10000000 74139853334664259435334291489303984352502147161986574323034928185344 20520471 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1654.1 s3_b17_l8_k272_1666.2 (by decide)
private theorem s3_b17_l8_k272_1668 : OddCensus 80879840001451919384001045261058892020911433267621717443310830747648 2542369522447455351261834138255005238997386649256710166632901639 ∧ GridScore 10000000 80879840001451919384001045261058892020911433267621717443310830747648 20520500 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1655.1 s3_b17_l8_k272_1667.2 (by decide)
private theorem s3_b17_l8_k272_1669 : OddCensus 87619826668239579332667799032813799689320719373256860563586733309952 2976424298414179611365299622786143201623508246802844952448850278 ∧ GridScore 10000000 87619826668239579332667799032813799689320719373256860563586733309952 20520529 :=
  checked_bundle (m:=219) (d:=138) (J:=3) (z:=5) s3_b17_l8_k272_1659.1 s3_b17_l8_k272_1668.2 (by decide)
private theorem s3_b17_l8_k272_1670 : OddCensus 94359813335027239281334552804568707357730005478892003683862635872256 3096027337178015710251137531340532617068592516815984403755701648 ∧ GridScore 10000000 94359813335027239281334552804568707357730005478892003683862635872256 20520555 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1657.1 s3_b17_l8_k272_1669.2 (by decide)
private theorem s3_b17_l8_k272_1671 : OddCensus 101099800001814899230001306576323615026139291584527146804138538434560 3401442846608422848483067304931944637623320904742787155510129806 ∧ GridScore 10000000 101099800001814899230001306576323615026139291584527146804138538434560 20520580 :=
  checked_bundle (m:=220) (d:=138) (J:=3) (z:=5) s3_b17_l8_k272_1653.1 s3_b17_l8_k272_1670.2 (by decide)
private theorem s3_b17_l8_k272_1672 : OddCensus 107839786668602559178668060348078522694548577690162289924414440996864 3653519183130842694556739271500808234236282872920504343867865200 ∧ GridScore 10000000 107839786668602559178668060348078522694548577690162289924414440996864 20520603 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1658.1 s3_b17_l8_k272_1671.2 (by decide)
private theorem s3_b17_l8_k272_1673 : OddCensus 121319760002177879076001567891588338031367149901432576164966246121472 3756130325137143850795276220678040499906254241365649645437332725 ∧ GridScore 10000000 121319760002177879076001567891588338031367149901432576164966246121472 20520642 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1660.1 s3_b17_l8_k272_1672.2 (by decide)
private theorem s3_b17_l8_k272_1674 : OddCensus 134799733335753198973335075435098153368185722112702862405518051246080 4425816876986168484031999103318402415373515709962045437339945845 ∧ GridScore 10000000 134799733335753198973335075435098153368185722112702862405518051246080 20520679 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1661.1 s3_b17_l8_k272_1673.2 (by decide)
private theorem s3_b17_l8_k272_1675 : OddCensus 148279706669328518870668582978607968705004294323973148646069856370688 4792675692298757214424996163063720910659281167198775352171027510 ∧ GridScore 10000000 148279706669328518870668582978607968705004294323973148646069856370688 20520712 :=
  checked_bundle (m:=223) (d:=140) (J:=3) (z:=5) s3_b17_l8_k272_1659.1 s3_b17_l8_k272_1674.2 (by decide)
private theorem s3_b17_l8_k272_1676 : OddCensus 161759680002903838768002090522117784041822866535243434886621661495296 4822675370228593075658429819132388954661897952454651408130366171 ∧ GridScore 10000000 161759680002903838768002090522117784041822866535243434886621661495296 20520740 :=
  checked_bundle (m:=223) (d:=140) (J:=3) (z:=5) s3_b17_l8_k272_1660.1 s3_b17_l8_k272_1675.2 (by decide)
private theorem s3_b17_l8_k272_1677 : OddCensus 175239653336479158665335598065627599378641438746513721127173466619904 5737009441970603848488079635261777867586051578149484824127533688 ∧ GridScore 10000000 175239653336479158665335598065627599378641438746513721127173466619904 20520768 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1665.1 s3_b17_l8_k272_1676.2 (by decide)
private theorem s3_b17_l8_k272_1678 : OddCensus 188719626670054478562669105609137414715460010957784007367725271744512 6135859545504907283487622507877452542799582293042550450977665827 ∧ GridScore 10000000 188719626670054478562669105609137414715460010957784007367725271744512 20520794 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1665.1 s3_b17_l8_k272_1677.2 (by decide)
private theorem s3_b17_l8_k272_1679 : OddCensus 202199600003629798460002613152647230052278583169054293608277076869120 6444001398257004381038265907423434287695462008594645903788603608 ∧ GridScore 10000000 202199600003629798460002613152647230052278583169054293608277076869120 20520817 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1666.1 s3_b17_l8_k272_1678.2 (by decide)
private theorem s3_b17_l8_k272_1680 : OddCensus 215679573337205118357336120696157045389097155380324579848828881993728 6855147201521192705857663417154780542398384511181558088537490641 ∧ GridScore 10000000 215679573337205118357336120696157045389097155380324579848828881993728 20520839 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1666.1 s3_b17_l8_k272_1679.2 (by decide)
private theorem s3_b17_l8_k272_1681 : OddCensus 242639520004355758152003135783176676062734299802865152329932492242944 7476119161617715249094604255031160295432456680299656383619546035 ∧ GridScore 10000000 242639520004355758152003135783176676062734299802865152329932492242944 20520878 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1668.1 s3_b17_l8_k272_1680.2 (by decide)
private theorem s3_b17_l8_k272_1682 : OddCensus 269599466671506397946670150870196306736371444225405724811036102492160 8645500959220850442629130901882614715115342159989646278953483652 ∧ GridScore 10000000 269599466671506397946670150870196306736371444225405724811036102492160 20520914 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1670.1 s3_b17_l8_k272_1681.2 (by decide)
private theorem s3_b17_l8_k272_1683 : OddCensus 296559413338657037741337165957215937410008588647946297292139712741376 9202992805173677426934732642042890332283032516094166219065647204 ∧ GridScore 10000000 296559413338657037741337165957215937410008588647946297292139712741376 20520946 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1672.1 s3_b17_l8_k272_1682.2 (by decide)
private theorem s3_b17_l8_k272_1684 : OddCensus 323519360005807677536004181044235568083645733070486869773243322990592 9305603947179978583173269591220122597953003884539311520635114729 ∧ GridScore 10000000 323519360005807677536004181044235568083645733070486869773243322990592 20520973 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1673.1 s3_b17_l8_k272_1683.2 (by decide)
private theorem s3_b17_l8_k272_1685 : OddCensus 350479306672958317330671196131255198757282877493027442254346933239808 11144459084162648807724576758726601505069467500236222413018544425 ∧ GridScore 10000000 350479306672958317330671196131255198757282877493027442254346933239808 20521000 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1673.1 s3_b17_l8_k272_1684.2 (by decide)
private theorem s3_b17_l8_k272_1686 : OddCensus 377439253340108957125338211218274829430920021915568014735450543489024 11567900587156722022363828905573619339261781790516981155666186352 ∧ GridScore 10000000 377439253340108957125338211218274829430920021915568014735450543489024 20521024 :=
  checked_bundle (m:=221) (d:=139) (J:=3) (z:=5) s3_b17_l8_k272_1673.1 s3_b17_l8_k272_1685.2 (by decide)
private theorem s3_b17_l8_k272_1687 : OddCensus 404399200007259596920005226305294460104557166338108587216554153738240 12581415332846142035141358505821427164985325317387263343921012017 ∧ GridScore 10000000 404399200007259596920005226305294460104557166338108587216554153738240 20521047 :=
  checked_bundle (m:=222) (d:=140) (J:=3) (z:=5) s3_b17_l8_k272_1678.1 s3_b17_l8_k272_1686.2 (by decide)
private theorem s3_b17_l8_k272_1688 : OddCensus 431359146674410236714672241392314090778194310760649159697657763987456 13146885803292845174225419874945512101732022417215144220927039177 ∧ GridScore 10000000 431359146674410236714672241392314090778194310760649159697657763987456 20521068 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1676.1 s3_b17_l8_k272_1687.2 (by decide)
private theorem s3_b17_l8_k272_1689 : OddCensus 485279040008711516304006271566353352125468599605730304659864984485888 14356389919166881372133892191205318448825790421197074258996399657 ∧ GridScore 10000000 485279040008711516304006271566353352125468599605730304659864984485888 20521105 :=
  checked_bundle (m:=223) (d:=140) (J:=3) (z:=5) s3_b17_l8_k272_1673.1 s3_b17_l8_k272_1688.2 (by decide)
private theorem s3_b17_l8_k272_1690 : OddCensus 539198933343012795893340301740392613472742888450811449622072204984320 16792786403354195592260384402266893355779641253098707486492190599 ∧ GridScore 10000000 539198933343012795893340301740392613472742888450811449622072204984320 20521140 :=
  checked_bundle (m:=223) (d:=140) (J:=3) (z:=5) s3_b17_l8_k272_1674.1 s3_b17_l8_k272_1689.2 (by decide)
private theorem s3_b17_l8_k272_1691 : OddCensus 593118826677314075482674331914431874820017177295892594584279425482752 17954094445606862170613650158238944738491883797528881838933054649 ∧ GridScore 10000000 593118826677314075482674331914431874820017177295892594584279425482752 20521171 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1680.1 s3_b17_l8_k272_1690.2 (by decide)
private theorem s3_b17_l8_k272_1692 : OddCensus 647038720011615355072008362088471136167291466140973739546486645981184 18575066405703384713850590996115324491525955966646980134015110043 ∧ GridScore 10000000 647038720011615355072008362088471136167291466140973739546486645981184 20521198 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1681.1 s3_b17_l8_k272_1691.2 (by decide)
private theorem s3_b17_l8_k272_1693 : OddCensus 700958613345916634661342392262510397514565754986054884508693866479616 21637398833015210130496003591052694790965355847896621744466134086 ∧ GridScore 10000000 700958613345916634661342392262510397514565754986054884508693866479616 20521224 :=
  checked_bundle (m:=223) (d:=140) (J:=3) (z:=5) s3_b17_l8_k272_1677.1 s3_b17_l8_k272_1692.2 (by decide)
private theorem s3_b17_l8_k272_1694 : OddCensus 754878506680217914250676422436549658861840043831136029470901086978048 22519185014327937273574114328237819960232216267923800966947938662 ∧ GridScore 10000000 754878506680217914250676422436549658861840043831136029470901086978048 20521247 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1682.1 s3_b17_l8_k272_1693.2 (by decide)
private theorem s3_b17_l8_k272_1695 : OddCensus 808798400014519193840010452610588920209114332676217174433108307476480 23802958868887803152385315792089582457665475926094924806909444047 ∧ GridScore 10000000 808798400014519193840010452610588920209114332676217174433108307476480 20521269 :=
  checked_bundle (m:=223) (d:=140) (J:=3) (z:=5) s3_b17_l8_k272_1678.1 s3_b17_l8_k272_1694.2 (by decide)
private theorem s3_b17_l8_k272_1696 : OddCensus 862718293348820473429344482784628181556388621521298319395315527974912 25871250351375214638018843688532130976568181436801351339279292669 ∧ GridScore 10000000 862718293348820473429344482784628181556388621521298319395315527974912 20521289 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1684.1 s3_b17_l8_k272_1695.2 (by decide)
private theorem s3_b17_l8_k272_1697 : OddCensus 970558080017423032608012543132706704250937199211460609319729968971776 27792879950291153004858556870352847799209716429757208038611890437 ∧ GridScore 10000000 970558080017423032608012543132706704250937199211460609319729968971776 20521325 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1685.1 s3_b17_l8_k272_1696.2 (by decide)
private theorem s3_b17_l8_k272_1698 : OddCensus 1078397866686025591786680603480785226945485776901622899244144409968640 30991058264306643585686805702470906682425405541624797718858423366 ∧ GridScore 10000000 1078397866686025591786680603480785226945485776901622899244144409968640 20521357 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1686.1 s3_b17_l8_k272_1697.2 (by decide)
private theorem s3_b17_l8_k272_1699 : OddCensus 1186237653354628150965348663828863749640034354591785189168558850965504 33164297492564735859270092245307854084250421195729255820478599717 ∧ GridScore 10000000 1186237653354628150965348663828863749640034354591785189168558850965504 20521385 :=
  checked_bundle (m:=226) (d:=142) (J:=3) (z:=5) s3_b17_l8_k272_1684.1 s3_b17_l8_k272_1698.2 (by decide)
private theorem s3_b17_l8_k272_1700 : OddCensus 1294077440023230710144016724176942272334582932281947479092973291962368 35003152629547406083821399412814332991366884811426166712862029413 ∧ GridScore 10000000 1294077440023230710144016724176942272334582932281947479092973291962368 20521410 :=
  checked_bundle (m:=226) (d:=142) (J:=3) (z:=5) s3_b17_l8_k272_1685.1 s3_b17_l8_k272_1699.2 (by decide)
private theorem s3_b17_l8_k272_1701 : OddCensus 1401917226691833269322684784525020795029131509972109769017387732959232 41765417702546951887961354569706262796990014647380185924882209617 ∧ GridScore 10000000 1401917226691833269322684784525020795029131509972109769017387732959232 20521435 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1690.1 s3_b17_l8_k272_1700.2 (by decide)
private theorem s3_b17_l8_k272_1702 : OddCensus 1509757013360435828501352844873099317723680087662272058941802173956096 44457380051635101111861945240663065930488318091708071055531932547 ∧ GridScore 10000000 1509757013360435828501352844873099317723680087662272058941802173956096 20521458 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1690.1 s3_b17_l8_k272_1701.2 (by decide)
private theorem s3_b17_l8_k272_1703 : OddCensus 1617596800029038387680020905221177840418228665352434348866216614952960 45701462555821035832503617010949355228725632013397191214921964669 ∧ GridScore 10000000 1617596800029038387680020905221177840418228665352434348866216614952960 20521479 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1691.1 s3_b17_l8_k272_1702.2 (by decide)
private theorem s3_b17_l8_k272_1704 : OddCensus 1725436586697640946858688965569256363112777243042596638790631055949824 49097171326938975741929554534096776030783079004102120447602911065 ∧ GridScore 10000000 1725436586697640946858688965569256363112777243042596638790631055949824 20521498 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1692.1 s3_b17_l8_k272_1703.2 (by decide)
private theorem s3_b17_l8_k272_1705 : OddCensus 1941116160034846065216025086265413408501874398422921218639459937943552 54934240565272218524763963814305187379245853706938592995652826110 ∧ GridScore 10000000 1941116160034846065216025086265413408501874398422921218639459937943552 20521534 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1693.1 s3_b17_l8_k272_1704.2 (by decide)
private theorem s3_b17_l8_k272_1706 : OddCensus 2156795733372051183573361206961570453890971553803245798488288819937280 61282725906694512257931661907718156731034392392880488286383244618 ∧ GridScore 10000000 2156795733372051183573361206961570453890971553803245798488288819937280 20521566 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1694.1 s3_b17_l8_k272_1705.2 (by decide)
private theorem s3_b17_l8_k272_1707 : OddCensus 2372475306709256301930697327657727499280068709183570378337117701931008 65242318582828942061407938478484285387669406087449038465127696339 ∧ GridScore 10000000 2372475306709256301930697327657727499280068709183570378337117701931008 20521594 :=
  checked_bundle (m:=227) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1697.1 s3_b17_l8_k272_1706.2 (by decide)
private theorem s3_b17_l8_k272_1708 : OddCensus 2588154880046461420288033448353884544669165864563894958185946583924736 68440496896844432642236187310602344270885095199316628145374229268 ∧ GridScore 10000000 2588154880046461420288033448353884544669165864563894958185946583924736 20521619 :=
  checked_bundle (m:=227) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1698.1 s3_b17_l8_k272_1707.2 (by decide)
private theorem s3_b17_l8_k272_1709 : OddCensus 2803834453383666538645369569050041590058263019944219538034775465918464 80853546400758888034800340023035407649321080952928808788689293330 ∧ GridScore 10000000 2803834453383666538645369569050041590058263019944219538034775465918464 20521644 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1698.1 s3_b17_l8_k272_1708.2 (by decide)
private theorem s3_b17_l8_k272_1710 : OddCensus 3019514026720871657002705689746198635447360175324544117883604347912192 83449692732349696342627372427308911173409019204069785556518156517 ∧ GridScore 10000000 3019514026720871657002705689746198635447360175324544117883604347912192 20521666 :=
  checked_bundle (m:=226) (d:=142) (J:=3) (z:=5) s3_b17_l8_k272_1695.1 s3_b17_l8_k272_1709.2 (by decide)
private theorem s3_b17_l8_k272_1711 : OddCensus 3235193600058076775360041810442355680836457330704868697732433229905920 88659033712993083183050025950728675064717917627465874572456419757 ∧ GridScore 10000000 3235193600058076775360041810442355680836457330704868697732433229905920 20521686 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1699.1 s3_b17_l8_k272_1710.2 (by decide)
private theorem s3_b17_l8_k272_1712 : OddCensus 3450873173395281893717377931138512726225554486085193277581262111899648 95964588010085319997690920474462998154356059509077501533088463385 ∧ GridScore 10000000 3450873173395281893717377931138512726225554486085193277581262111899648 20521705 :=
  checked_bundle (m:=224) (d:=141) (J:=3) (z:=5) s3_b17_l8_k272_1700.1 s3_b17_l8_k272_1711.2 (by decide)
private theorem s3_b17_l8_k272_1713 : OddCensus 3882232320069692130432050172530826817003748796845842437278919875887104 102567138900460915413977273664734101141317657475194630618388878330 ∧ GridScore 10000000 3882232320069692130432050172530826817003748796845842437278919875887104 20521739 :=
  checked_bundle (m:=226) (d:=142) (J:=3) (z:=5) s3_b17_l8_k272_1698.1 s3_b17_l8_k272_1712.2 (by decide)
private theorem s3_b17_l8_k272_1714 : OddCensus 4313591466744102367146722413923140907781943107606491596976577639874560 116669724901411386325608971534614914286291381784894060869930797175 ∧ GridScore 10000000 4313591466744102367146722413923140907781943107606491596976577639874560 20521770 :=
  checked_bundle (m:=226) (d:=142) (J:=3) (z:=5) s3_b17_l8_k272_1699.1 s3_b17_l8_k272_1713.2 (by decide)
private theorem s3_b17_l8_k272_1715 : OddCensus 4744950613418512603861394655315454998560137418367140756674235403862016 129833117830347796637862727030568062556165233022322253848684437914 ∧ GridScore 10000000 4744950613418512603861394655315454998560137418367140756674235403862016 20521798 :=
  checked_bundle (m:=227) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1705.1 s3_b17_l8_k272_1714.2 (by decide)
private theorem s3_b17_l8_k272_1716 : OddCensus 5176309760092922840576066896707769089338331729127789916371893167849472 133435962644757318460877146753000601460416381422376539897050772144 ∧ GridScore 10000000 5176309760092922840576066896707769089338331729127789916371893167849472 20521822 :=
  checked_bundle (m:=228) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1698.1 s3_b17_l8_k272_1715.2 (by decide)
private theorem s3_b17_l8_k272_1717 : OddCensus 5607668906767333077290739138100083180116526039888439076069550931836928 151821501005866508854297647184057857618826695992062820404827614993 ∧ GridScore 10000000 5607668906767333077290739138100083180116526039888439076069550931836928 20521845 :=
  checked_bundle (m:=226) (d:=142) (J:=3) (z:=5) s3_b17_l8_k272_1702.1 s3_b17_l8_k272_1716.2 (by decide)
private theorem s3_b17_l8_k272_1718 : OddCensus 6039028053441743314005411379492397270894720350649088235767208695824384 158865915164173414702781392498812879358818630231678614531417211094 ∧ GridScore 10000000 6039028053441743314005411379492397270894720350649088235767208695824384 20521866 :=
  checked_bundle (m:=227) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1707.1 s3_b17_l8_k272_1717.2 (by decide)
private theorem s3_b17_l8_k272_1719 : OddCensus 6470387200116153550720083620884711361672914661409737395464866459811840 168390639053862762122413667804535433462270165560051841946820336005 ∧ GridScore 10000000 6470387200116153550720083620884711361672914661409737395464866459811840 20521885 :=
  checked_bundle (m:=226) (d:=142) (J:=3) (z:=5) s3_b17_l8_k272_1704.1 s3_b17_l8_k272_1718.2 (by decide)
private theorem s3_b17_l8_k272_1720 : OddCensus 6901746346790563787434755862277025452451108972170386555162524223799296 186157055064888383543296488411787710553881648918483286644791993544 ∧ GridScore 10000000 6901746346790563787434755862277025452451108972170386555162524223799296 20521903 :=
  checked_bundle (m:=226) (d:=142) (J:=3) (z:=5) s3_b17_l8_k272_1705.1 s3_b17_l8_k272_1719.2 (by decide)
private theorem s3_b17_l8_k272_1721 : OddCensus 7764464640139384260864100345061653634007497593691684874557839751774208 201007349610606450352698170775122987830096986600541365852003837463 ∧ GridScore 10000000 7764464640139384260864100345061653634007497593691684874557839751774208 20521936 :=
  checked_bundle (m:=227) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1711.1 s3_b17_l8_k272_1720.2 (by decide)
private theorem s3_b17_l8_k272_1722 : OddCensus 8627182933488204734293444827846281815563886215212983193953155279749120 227037623223967581695613756102923029713964973310998908025893784042 ∧ GridScore 10000000 8627182933488204734293444827846281815563886215212983193953155279749120 20521966 :=
  checked_bundle (m:=227) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1712.1 s3_b17_l8_k272_1721.2 (by decide)
private theorem s3_b17_l8_k272_1723 : OddCensus 9489901226837025207722789310630909997120274836734281513348470807724032 241940635928101286366659048848617591216385928158378623530728717850 ∧ GridScore 10000000 9489901226837025207722789310630909997120274836734281513348470807724032 20521992 :=
  checked_bundle (m:=229) (d:=144) (J:=3) (z:=5) s3_b17_l8_k272_1709.1 s3_b17_l8_k272_1722.2 (by decide)
private theorem s3_b17_l8_k272_1724 : OddCensus 10352619520185845681152133793415538178676663458255579832743786335698944 249746123240335481514908734776310858631782764832915689314495844277 ∧ GridScore 10000000 10352619520185845681152133793415538178676663458255579832743786335698944 20522014 :=
  checked_bundle (m:=229) (d:=144) (J:=3) (z:=5) s3_b17_l8_k272_1711.1 s3_b17_l8_k272_1723.2 (by decide)
private theorem s3_b17_l8_k272_1725 : OddCensus 11215337813534666154581478276200166360233052079776878152139101863673856 297819279031118606738384128028882983957922961308429875448268334595 ∧ GridScore 10000000 11215337813534666154581478276200166360233052079776878152139101863673856 20522037 :=
  checked_bundle (m:=226) (d:=142) (J:=3) (z:=5) s3_b17_l8_k272_1710.1 s3_b17_l8_k272_1724.2 (by decide)
private theorem s3_b17_l8_k272_1726 : OddCensus 12078056106883486628010822758984794541789440701298176471534417391648768 315316622394148277305969841164562124184543382083770345420969527143 ∧ GridScore 10000000 12078056106883486628010822758984794541789440701298176471534417391648768 20522058 :=
  checked_bundle (m:=226) (d:=142) (J:=3) (z:=5) s3_b17_l8_k272_1711.1 s3_b17_l8_k272_1725.2 (by decide)
private theorem s3_b17_l8_k272_1727 : OddCensus 12940774400232307101440167241769422723345829322819474790929732919623680 320683155807446263743624054793657789402714829710835692029629801654 ∧ GridScore 10000000 12940774400232307101440167241769422723345829322819474790929732919623680 20522076 :=
  checked_bundle (m:=227) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1716.1 s3_b17_l8_k272_1726.2 (by decide)
private theorem s3_b17_l8_k272_1728 : OddCensus 13803492693581127574869511724554050904902217944340773110325048447598592 357793413484824348665319246028780764355354989109367887750664547454 ∧ GridScore 10000000 13803492693581127574869511724554050904902217944340773110325048447598592 20522094 :=
  checked_bundle (m:=227) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1717.1 s3_b17_l8_k272_1727.2 (by decide)
private theorem s3_b17_l8_k272_1729 : OddCensus 15528929280278768521728200690123307268014995187383369749115679503548416 393087270849089496461709957453324058993028303506202824505915171417 ∧ GridScore 10000000 15528929280278768521728200690123307268014995187383369749115679503548416 20522126 :=
  checked_bundle (m:=227) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1719.1 s3_b17_l8_k272_1728.2 (by decide)
private theorem s3_b17_l8_k272_1730 : OddCensus 17254365866976409468586889655692563631127772430425966387906310559498240 447745897283549323211011045502254804377487452664064057617087345109 ∧ GridScore 10000000 17254365866976409468586889655692563631127772430425966387906310559498240 20522155 :=
  checked_bundle (m:=227) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1720.1 s3_b17_l8_k272_1729.2 (by decide)
private theorem s3_b17_l8_k272_1731 : OddCensus 18979802453674050415445578621261819994240549673468563026696941615448064 473995680060551305518015064835222224752956390402962449888906464033 ∧ GridScore 10000000 18979802453674050415445578621261819994240549673468563026696941615448064 20522180 :=
  checked_bundle (m:=229) (d:=144) (J:=3) (z:=5) s3_b17_l8_k272_1717.1 s3_b17_l8_k272_1730.2 (by decide)
private theorem s3_b17_l8_k272_1732 : OddCensus 20705239040371691362304267586831076357353326916511159665487572671397888 490564818108547558786131085455699800596399859970951471430899185045 ∧ GridScore 10000000 20705239040371691362304267586831076357353326916511159665487572671397888 20522202 :=
  checked_bundle (m:=229) (d:=144) (J:=3) (z:=5) s3_b17_l8_k272_1719.1 s3_b17_l8_k272_1731.2 (by decide)
private theorem s3_b17_l8_k272_1733 : OddCensus 22430675627069332309162956552400332720466104159553756304278203727347712 576393052208406667034475788945348180369023433177502639778678198384 ∧ GridScore 10000000 22430675627069332309162956552400332720466104159553756304278203727347712 20522224 :=
  checked_bundle (m:=226) (d:=142) (J:=3) (z:=5) s3_b17_l8_k272_1718.1 s3_b17_l8_k272_1732.2 (by decide)
private theorem s3_b17_l8_k272_1734 : OddCensus 24156112213766973256021645517969589083578881402596352943068834783297536 597710302937210282403878174125866248306752979906451012582628873919 ∧ GridScore 10000000 24156112213766973256021645517969589083578881402596352943068834783297536 20522244 :=
  checked_bundle (m:=227) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1723.1 s3_b17_l8_k272_1733.2 (by decide)
private theorem s3_b17_l8_k272_1735 : OddCensus 25881548800464614202880334483538845446691658645638949581859465839247360 624240509565713372080402550857625234516379661409833993579653903297 ∧ GridScore 10000000 25881548800464614202880334483538845446691658645638949581859465839247360 20522262 :=
  checked_bundle (m:=227) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1724.1 s3_b17_l8_k272_1734.2 (by decide)
private theorem s3_b17_l8_k272_1736 : OddCensus 27606985387162255149739023449108101809804435888681546220650096895197184 699735596678327304806934558370935107824989492605988789279796680155 ∧ GridScore 10000000 27606985387162255149739023449108101809804435888681546220650096895197184 20522279 :=
  checked_bundle (m:=230) (d:=145) (J:=3) (z:=5) s3_b17_l8_k272_1727.1 s3_b17_l8_k272_1735.2 (by decide)
private theorem s3_b17_l8_k272_1737 : OddCensus 31057858560557537043456401380246614536029990374766739498231359007096832 725201904510128481362235175325364141917580469774728067756846991410 ∧ GridScore 10000000 31057858560557537043456401380246614536029990374766739498231359007096832 20522309 :=
  checked_bundle (m:=229) (d:=144) (J:=3) (z:=5) s3_b17_l8_k272_1723.1 s3_b17_l8_k272_1736.2 (by decide)
private theorem s3_b17_l8_k272_1738 : OddCensus 34508731733952818937173779311385127262255544860851932775812621118996480 813550936586033875676414215665848501116509730051990040911633830097 ∧ GridScore 10000000 34508731733952818937173779311385127262255544860851932775812621118996480 20522336 :=
  checked_bundle (m:=229) (d:=144) (J:=3) (z:=5) s3_b17_l8_k272_1724.1 s3_b17_l8_k272_1737.2 (by decide)
private theorem s3_b17_l8_k272_1739 : OddCensus 37959604907348100830891157242523639988481099346937126053393883230896128 919072333166959421417999040508362539199987521765038384613044172098 ∧ GridScore 10000000 37959604907348100830891157242523639988481099346937126053393883230896128 20522361 :=
  checked_bundle (m:=231) (d:=145) (J:=3) (z:=5) s3_b17_l8_k272_1722.1 s3_b17_l8_k272_1738.2 (by decide)
private theorem s3_b17_l8_k272_1740 : OddCensus 41410478080743382724608535173662152714706653833022319330975145342795776 933975345871093126089044333254057100702408476612418100117879105906 ∧ GridScore 10000000 41410478080743382724608535173662152714706653833022319330975145342795776 20522382 :=
  checked_bundle (m:=231) (d:=145) (J:=3) (z:=5) s3_b17_l8_k272_1723.1 s3_b17_l8_k272_1739.2 (by decide)
private theorem s3_b17_l8_k272_1741 : OddCensus 44861351254138664618325913104800665440932208319107512608556407454695424 1082685316357865141158683435743900590407146801533892054089841957794 ∧ GridScore 10000000 44861351254138664618325913104800665440932208319107512608556407454695424 20522403 :=
  checked_bundle (m:=229) (d:=144) (J:=3) (z:=5) s3_b17_l8_k272_1728.1 s3_b17_l8_k272_1740.2 (by decide)
private theorem s3_b17_l8_k272_1742 : OddCensus 48312224427533946512043291035939178167157762805192705886137669566595072 1184977785869665713864322201223266569638078470040845185979391486422 ∧ GridScore 10000000 48312224427533946512043291035939178167157762805192705886137669566595072 20522422 :=
  checked_bundle (m:=227) (d:=143) (J:=3) (z:=5) s3_b17_l8_k272_1731.1 s3_b17_l8_k272_1741.2 (by decide)
private theorem s3_b17_l8_k272_1743 : OddCensus 51763097600929228405760668967077690893383317291277899163718931678494720 1198522718485801488121003501581234976828352539533451898216112294017 ∧ GridScore 10000000 51763097600929228405760668967077690893383317291277899163718931678494720 20522439 :=
  checked_bundle (m:=229) (d:=144) (J:=3) (z:=5) s3_b17_l8_k272_1729.1 s3_b17_l8_k272_1742.2 (by decide)
private theorem s3_b17_l8_k272_1744 : OddCensus 55213970774324510299478046898216203619608871777363092441300193790394368 1333724889683932514036233944042956813996344112294038038698304179969 ∧ GridScore 10000000 55213970774324510299478046898216203619608871777363092441300193790394368 20522456 :=
  checked_bundle (m:=229) (d:=144) (J:=3) (z:=5) s3_b17_l8_k272_1730.1 s3_b17_l8_k272_1743.2 (by decide)
private theorem s3_b17_l8_k272_1745 : OddCensus 62115717121115074086912802760493229072059980749533478996462718014193664 1440518217224605695509167317788715326155345473635661338341143011153 ∧ GridScore 10000000 62115717121115074086912802760493229072059980749533478996462718014193664 20522485 :=
  checked_bundle (m:=229) (d:=144) (J:=3) (z:=5) s3_b17_l8_k272_1731.1 s3_b17_l8_k272_1744.2 (by decide)
private theorem s3_b17_l8_k272_1746 : OddCensus 69017463467905637874347558622770254524511089721703865551625242237992960 1609657599875517577176626350339011218236221349863418628007236374579 ∧ GridScore 10000000 69017463467905637874347558622770254524511089721703865551625242237992960 20522511 :=
  checked_bundle (m:=230) (d:=145) (J:=3) (z:=5) s3_b17_l8_k272_1737.1 s3_b17_l8_k272_1745.2 (by decide)
private theorem s3_b17_l8_k272_1747 : OddCensus 75919209814696201661782314485047279976962198693874252106787766461792256 1711765509881323601649729442790327686984152108828050416044899048487 ∧ GridScore 10000000 75919209814696201661782314485047279976962198693874252106787766461792256 20522534 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1735.1 s3_b17_l8_k272_1746.2 (by decide)
private theorem s3_b17_l8_k272_1748 : OddCensus 82820956161486765449217070347324305429413307666044638661950290685591552 1787260596993937534376261450303637560292761940024205211745041825345 ∧ GridScore 10000000 82820956161486765449217070347324305429413307666044638661950290685591552 20522554 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1736.1 s3_b17_l8_k272_1747.2 (by decide)
private theorem s3_b17_l8_k272_1749 : OddCensus 89722702508277329236651826209601330881864416638215025217112814909390848 2071132668483736249278975843985889055969232465297877391868379741409 ∧ GridScore 10000000 89722702508277329236651826209601330881864416638215025217112814909390848 20522574 :=
  checked_bundle (m:=230) (d:=145) (J:=3) (z:=5) s3_b17_l8_k272_1740.1 s3_b17_l8_k272_1748.2 (by decide)
private theorem s3_b17_l8_k272_1750 : OddCensus 96624448855067893024086582071878356334315525610385411772275339133190144 2255529255019881265514892909168394885804696518226501307806221524350 ∧ GridScore 10000000 96624448855067893024086582071878356334315525610385411772275339133190144 20522592 :=
  checked_bundle (m:=229) (d:=144) (J:=3) (z:=5) s3_b17_l8_k272_1737.1 s3_b17_l8_k272_1749.2 (by decide)
private theorem s3_b17_l8_k272_1751 : OddCensus 103526195201858456811521337934155381786766634582555798327437863356989440 2336072799783552464680822263581185977588228941829226215177241236610 ∧ GridScore 10000000 103526195201858456811521337934155381786766634582555798327437863356989440 20522609 :=
  checked_bundle (m:=229) (d:=144) (J:=3) (z:=5) s3_b17_l8_k272_1737.1 s3_b17_l8_k272_1750.2 (by decide)
private theorem s3_b17_l8_k272_1752 : OddCensus 110427941548649020598956093796432407239217743554726184882600387580788736 2550359833640374765771989378407416217901646192892363018310911889883 ∧ GridScore 10000000 110427941548649020598956093796432407239217743554726184882600387580788736 20522625 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1739.1 s3_b17_l8_k272_1751.2 (by decide)
private theorem s3_b17_l8_k272_1753 : OddCensus 124231434242230148173825605520986458144119961499066957992925436028387328 2775839726507302823974090411587253636283057137968107219041247844323 ∧ GridScore 10000000 124231434242230148173825605520986458144119961499066957992925436028387328 20522653 :=
  checked_bundle (m:=231) (d:=145) (J:=3) (z:=5) s3_b17_l8_k272_1736.1 s3_b17_l8_k272_1752.2 (by decide)
private theorem s3_b17_l8_k272_1754 : OddCensus 138034926935811275748695117245540509049022179443407731103250484475985920 3108651054490215503569136902399416578857783913885990599135411336926 ∧ GridScore 10000000 138034926935811275748695117245540509049022179443407731103250484475985920 20522679 :=
  checked_bundle (m:=229) (d:=144) (J:=3) (z:=5) s3_b17_l8_k272_1740.1 s3_b17_l8_k272_1753.2 (by decide)
private theorem s3_b17_l8_k272_1755 : OddCensus 151838419629392403323564628970094559953924397387748504213575532923584512 3373572719117021947259657285446639881763897434369884743146602584397 ∧ GridScore 10000000 151838419629392403323564628970094559953924397387748504213575532923584512 20522702 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1743.1 s3_b17_l8_k272_1754.2 (by decide)
private theorem s3_b17_l8_k272_1756 : OddCensus 165641912322973530898434140694648610858826615332089277323900581371183104 3492327803544965617213225281127574193954478399127692531733400197715 ∧ GridScore 10000000 165641912322973530898434140694648610858826615332089277323900581371183104 20522722 :=
  checked_bundle (m:=233) (d:=147) (J:=3) (z:=5) s3_b17_l8_k272_1748.1 s3_b17_l8_k272_1755.2 (by decide)
private theorem s3_b17_l8_k272_1757 : OddCensus 179445405016554658473303652419202661763728833276430050434225629818781696 4048131540614556404839778113078534893389509944655595744760055852158 ∧ GridScore 10000000 179445405016554658473303652419202661763728833276430050434225629818781696 20522741 :=
  checked_bundle (m:=231) (d:=145) (J:=3) (z:=5) s3_b17_l8_k272_1740.1 s3_b17_l8_k272_1756.2 (by decide)
private theorem s3_b17_l8_k272_1758 : OddCensus 193248897710135786048173164143756712668631051220770823544550678266380288 4328470100664543151099943580170767349405652468408959684170349237554 ∧ GridScore 10000000 193248897710135786048173164143756712668631051220770823544550678266380288 20522759 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1746.1 s3_b17_l8_k272_1757.2 (by decide)
private theorem s3_b17_l8_k272_1759 : OddCensus 207052390403716913623042675868310763573533269165111596654875726713978880 4645151335584624912476248623250464117068191212311042568915143426702 ∧ GridScore 10000000 207052390403716913623042675868310763573533269165111596654875726713978880 20522776 :=
  checked_bundle (m:=231) (d:=145) (J:=3) (z:=5) s3_b17_l8_k272_1742.1 s3_b17_l8_k272_1758.2 (by decide)
private theorem s3_b17_l8_k272_1760 : OddCensus 220855883097298041197912187592864814478435487109452369765200775161577472 4958072831187084887462753891828075639753562448597277451934051998067 ∧ GridScore 10000000 220855883097298041197912187592864814478435487109452369765200775161577472 20522791 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1747.1 s3_b17_l8_k272_1759.2 (by decide)
private theorem s3_b17_l8_k272_1761 : OddCensus 248462868484460296347651211041972916288239922998133915985850872056774656 5049835597940768223084242126101744917696079282278854479140777260915 ∧ GridScore 10000000 248462868484460296347651211041972916288239922998133915985850872056774656 20522817 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1748.1 s3_b17_l8_k272_1760.2 (by decide)
private theorem s3_b17_l8_k272_1762 : OddCensus 276069853871622551497390234491081018098044358886815462206500968951971840 6061866756124517069007537030932853469441900084190258786434579532515 ∧ GridScore 10000000 276069853871622551497390234491081018098044358886815462206500968951971840 20522842 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1750.1 s3_b17_l8_k272_1761.2 (by decide)
private theorem s3_b17_l8_k272_1763 : OddCensus 303676839258784806647129257940189119907848794775497008427151065847169024 6386156962665680442541577853483759358686052254461957154128164519105 ∧ GridScore 10000000 303676839258784806647129257940189119907848794775497008427151065847169024 20522864 :=
  checked_bundle (m:=234) (d:=147) (J:=3) (z:=5) s3_b17_l8_k272_1747.1 s3_b17_l8_k272_1762.2 (by decide)
private theorem s3_b17_l8_k272_1764 : OddCensus 331283824645947061796868281389297221717653230664178554647801162742366208 6461652049778294375268109860997069231994662085658111949828307295963 ∧ GridScore 10000000 331283824645947061796868281389297221717653230664178554647801162742366208 20522882 :=
  checked_bundle (m:=234) (d:=147) (J:=3) (z:=5) s3_b17_l8_k272_1748.1 s3_b17_l8_k272_1763.2 (by decide)
private theorem s3_b17_l8_k272_1765 : OddCensus 358890810033109316946607304838405323527457666552860100868451259637563392 7669702227927548857036061425284414672388033151350081120134850997678 ∧ GridScore 10000000 358890810033109316946607304838405323527457666552860100868451259637563392 20522900 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1753.1 s3_b17_l8_k272_1764.2 (by decide)
private theorem s3_b17_l8_k272_1766 : OddCensus 386497795420271572096346328287513425337262102441541647089101356532760576 8530008376427197248520815135302569436562739148491650479955054576886 ∧ GridScore 10000000 386497795420271572096346328287513425337262102441541647089101356532760576 20522917 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1754.1 s3_b17_l8_k272_1765.2 (by decide)
private theorem s3_b17_l8_k272_1767 : OddCensus 414104780807433827246085351736621527147066538330223193309751453427957760 8546276056068266651415771362062928841196646150977072711461637062876 ∧ GridScore 10000000 414104780807433827246085351736621527147066538330223193309751453427957760 20522932 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1754.1 s3_b17_l8_k272_1766.2 (by decide)
private theorem s3_b17_l8_k272_1768 : OddCensus 441711766194596082395824375185729628956870974218904739530401550323154944 9354960220852878209890955191076503370336645895170075066705450882942 ∧ GridScore 10000000 441711766194596082395824375185729628956870974218904739530401550323154944 20522947 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1755.1 s3_b17_l8_k272_1767.2 (by decide)
private theorem s3_b17_l8_k272_1769 : OddCensus 496925736968920592695302422083945832576479845996267831971701744113549312 10017477805438626994629186632723788908761113083636991066524871068855 ∧ GridScore 10000000 496925736968920592695302422083945832576479845996267831971701744113549312 20522973 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1756.1 s3_b17_l8_k272_1768.2 (by decide)
private theorem s3_b17_l8_k272_1770 : OddCensus 552139707743245102994780468982162036196088717773630924413001937903943680 11869028386213772116032590311849039122293940721906905414600246342206 ∧ GridScore 10000000 552139707743245102994780468982162036196088717773630924413001937903943680 20522997 :=
  checked_bundle (m:=230) (d:=145) (J:=3) (z:=5) s3_b17_l8_k272_1761.1 s3_b17_l8_k272_1769.2 (by decide)
private theorem s3_b17_l8_k272_1771 : OddCensus 607353678517569613294258515880378239815697589550994016854302131694338048 12391320035795287904599583791363322983000736073775735446582793148965 ∧ GridScore 10000000 607353678517569613294258515880378239815697589550994016854302131694338048 20523018 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1761.1 s3_b17_l8_k272_1770.2 (by decide)
private theorem s3_b17_l8_k272_1772 : OddCensus 662567649291894123593736562778594443435306461328357109295602325484732416 12391320035795287904599583791363322983000736073775735446582793148965 ∧ GridScore 10000000 662567649291894123593736562778594443435306461328357109295602325484732416 20523036 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1761.1 s3_b17_l8_k272_1771.2 (by decide)
private theorem s3_b17_l8_k272_1773 : OddCensus 717781620066218633893214609676810647054915333105720201736902519275126784 14821292921140190886313227926735707585272124306557380049821401081635 ∧ GridScore 10000000 717781620066218633893214609676810647054915333105720201736902519275126784 20523054 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1761.1 s3_b17_l8_k272_1772.2 (by decide)
private theorem s3_b17_l8_k272_1774 : OddCensus 772995590840543144192692656575026850674524204883083294178202713065521152 16014448732625435253329564606904346528660402832493726529378512914099 ∧ GridScore 10000000 772995590840543144192692656575026850674524204883083294178202713065521152 20523070 :=
  checked_bundle (m:=234) (d:=147) (J:=3) (z:=5) s3_b17_l8_k272_1758.1 s3_b17_l8_k272_1773.2 (by decide)
private theorem s3_b17_l8_k272_1775 : OddCensus 828209561614867654492170703473243054294133076660446386619502906855915520 16937116759280619364700805950259877994119624558372423011087030984415 ∧ GridScore 10000000 828209561614867654492170703473243054294133076660446386619502906855915520 20523085 :=
  checked_bundle (m:=232) (d:=146) (J:=3) (z:=5) s3_b17_l8_k272_1762.1 s3_b17_l8_k272_1774.2 (by decide)
private theorem s3_b17_l8_k272_1776 : OddCensus 883423532389192164791648750371459257913741948437809479060803100646309888 17473878706560073897541122358889436329951647272903433400991331128038 ∧ GridScore 10000000 883423532389192164791648750371459257913741948437809479060803100646309888 20523099 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1764.1 s3_b17_l8_k272_1775.2 (by decide)
private theorem s3_b17_l8_k272_1777 : OddCensus 993851473937841185390604844167891665152959691992535663943403488227098624 19073009956293838745759787358182039932801779719180574693390573672769 ∧ GridScore 10000000 993851473937841185390604844167891665152959691992535663943403488227098624 20523123 :=
  checked_bundle (m:=234) (d:=147) (J:=3) (z:=5) s3_b17_l8_k272_1761.1 s3_b17_l8_k272_1776.2 (by decide)
private theorem s3_b17_l8_k272_1778 : OddCensus 1104279415486490205989560937964324072392177435547261848826003875807887360 22422236840869766012129006468359864320398550593908932369726008679678 ∧ GridScore 10000000 1104279415486490205989560937964324072392177435547261848826003875807887360 20523146 :=
  checked_bundle (m:=234) (d:=147) (J:=3) (z:=5) s3_b17_l8_k272_1762.1 s3_b17_l8_k272_1777.2 (by decide)
private theorem s3_b17_l8_k272_1779 : OddCensus 1214707357035139226588517031760756479631395179101988033708604263388676096 24700446681147666357659869963246945039370426666630753001408902844955 ∧ GridScore 10000000 1214707357035139226588517031760756479631395179101988033708604263388676096 20523167 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1769.1 s3_b17_l8_k272_1778.2 (by decide)
private theorem s3_b17_l8_k272_1780 : OddCensus 1325135298583788247187473125557188886870612922656714218591204650969464832 24700446681147666357659869963246945039370426666630753001408902844955 ∧ GridScore 10000000 1325135298583788247187473125557188886870612922656714218591204650969464832 20523184 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1769.1 s3_b17_l8_k272_1779.2 (by decide)
private theorem s3_b17_l8_k272_1781 : OddCensus 1435563240132437267786429219353621294109830666211440403473805038550253568 28704463765457154641049379273404857195046583806702661441509545615459 ∧ GridScore 10000000 1435563240132437267786429219353621294109830666211440403473805038550253568 20523201 :=
  checked_bundle (m:=234) (d:=147) (J:=3) (z:=5) s3_b17_l8_k272_1765.1 s3_b17_l8_k272_1780.2 (by decide)
private theorem s3_b17_l8_k272_1782 : OddCensus 1545991181681086288385385313150053701349048409766166588356405426131042304 30745031130431587108387937954517268146262378052517937865187832869090 ∧ GridScore 10000000 1545991181681086288385385313150053701349048409766166588356405426131042304 20523217 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1771.1 s3_b17_l8_k272_1781.2 (by decide)
private theorem s3_b17_l8_k272_1783 : OddCensus 1656419123229735308984341406946486108588266153320892773239005813711831040 31918233319990050855875013415530087199706146879146606401877964415966 ∧ GridScore 10000000 1656419123229735308984341406946486108588266153320892773239005813711831040 20523231 :=
  checked_bundle (m:=234) (d:=147) (J:=3) (z:=5) s3_b17_l8_k272_1767.1 s3_b17_l8_k272_1782.2 (by decide)
private theorem s3_b17_l8_k272_1784 : OddCensus 1766847064778384329583297500742918515827483896875618958121606201292619776 34306217578204380975106943914475935889521300292133858881335723999057 ∧ GridScore 10000000 1766847064778384329583297500742918515827483896875618958121606201292619776 20523244 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1772.1 s3_b17_l8_k272_1783.2 (by decide)
private theorem s3_b17_l8_k272_1785 : OddCensus 1987702947875682370781209688335783330305919383985071327886806976454197248 38038902046188994297875589602689080724574373206984369431704560578249 ∧ GridScore 10000000 1987702947875682370781209688335783330305919383985071327886806976454197248 20523268 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1774.1 s3_b17_l8_k272_1784.2 (by decide)
private theorem s3_b17_l8_k272_1786 : OddCensus 2208558830972980411979121875928648144784354871094523697652007751615774720 42632312291771438250004501778675401222685923328611506397134086592590 ∧ GridScore 10000000 2208558830972980411979121875928648144784354871094523697652007751615774720 20523290 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1775.1 s3_b17_l8_k272_1785.2 (by decide)
private theorem s3_b17_l8_k272_1787 : OddCensus 2429414714070278453177034063521512959262790358203976067417208526777352192 46391962454769544795611713113133833042895803360791456448607659110533 ∧ GridScore 10000000 2429414714070278453177034063521512959262790358203976067417208526777352192 20523310 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1773.1 s3_b17_l8_k272_1786.2 (by decide)
private theorem s3_b17_l8_k272_1788 : OddCensus 2650270597167576494374946251114377773741225845313428437182409301938929664 47585118266254789162628049793302471986284081886727802928164770942997 ∧ GridScore 10000000 2650270597167576494374946251114377773741225845313428437182409301938929664 20523327 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1774.1 s3_b17_l8_k272_1787.2 (by decide)
private theorem s3_b17_l8_k272_1789 : OddCensus 2871126480264874535572858438707242588219661332422880806947610077100507136 55458916811215104578948043962036965614269506155644896723215080175903 ∧ GridScore 10000000 2871126480264874535572858438707242588219661332422880806947610077100507136 20523344 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1778.1 s3_b17_l8_k272_1788.2 (by decide)
private theorem s3_b17_l8_k272_1790 : OddCensus 3091982363362172576770770626300107402698096819532333176712810852262084608 60421167534076825241802124508491947409828454216015840541169534884970 ∧ GridScore 10000000 3091982363362172576770770626300107402698096819532333176712810852262084608 20523360 :=
  checked_bundle (m:=234) (d:=147) (J:=3) (z:=5) s3_b17_l8_k272_1774.1 s3_b17_l8_k272_1789.2 (by decide)
private theorem s3_b17_l8_k272_1791 : OddCensus 3312838246459470617968682813892972217176532306641785546478011627423662080 61407868870420264765236578289554835365893710624115157838618982285205 ∧ GridScore 10000000 3312838246459470617968682813892972217176532306641785546478011627423662080 20523374 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1780.1 s3_b17_l8_k272_1790.2 (by decide)
private theorem s3_b17_l8_k272_1792 : OddCensus 3533694129556768659166595001485837031654967793751237916243212402585239552 65078611089347524605994249122185624398546039019863598322339990229230 ∧ GridScore 10000000 3533694129556768659166595001485837031654967793751237916243212402585239552 20523387 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1780.1 s3_b17_l8_k272_1791.2 (by decide)
private theorem s3_b17_l8_k272_1793 : OddCensus 3975405895751364741562419376671566660611838767970142655773613952908394496 74793937757558705197479987946086736538090318801499223669839928197390 ∧ GridScore 10000000 3975405895751364741562419376671566660611838767970142655773613952908394496 20523411 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1782.1 s3_b17_l8_k272_1792.2 (by decide)
private theorem s3_b17_l8_k272_1794 : OddCensus 4417117661945960823958243751857296289568709742189047395304015503231549440 83199068613817222652443740199689012367445338263492253706398958818258 ∧ GridScore 10000000 4417117661945960823958243751857296289568709742189047395304015503231549440 20523432 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1783.1 s3_b17_l8_k272_1793.2 (by decide)
private theorem s3_b17_l8_k272_1795 : OddCensus 4858829428140556906354068127043025918525580716407952134834417053554704384 91845802832715862459646349646201108110293941915170814239082061673255 ∧ GridScore 10000000 4858829428140556906354068127043025918525580716407952134834417053554704384 20523451 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1781.1 s3_b17_l8_k272_1794.2 (by decide)
private theorem s3_b17_l8_k272_1796 : OddCensus 5300541194335152988749892502228755547482451690626856874364818603877859328 93886370197690294926984908327313519061509736160986090662760348926886 ∧ GridScore 10000000 5300541194335152988749892502228755547482451690626856874364818603877859328 20523468 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1782.1 s3_b17_l8_k272_1795.2 (by decide)
private theorem s3_b17_l8_k272_1797 : OddCensus 5742252960529749071145716877414485176439322664845761613895220154201014272 108596116461307649409603911893357482521034428295950915636539112770982 ∧ GridScore 10000000 5742252960529749071145716877414485176439322664845761613895220154201014272 20523484 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1786.1 s3_b17_l8_k272_1796.2 (by decide)
private theorem s3_b17_l8_k272_1798 : OddCensus 6183964726724345153541541252600214805396193639064666353425621704524169216 113232891412277765748353156880471249533580497927719049878301369071302 ∧ GridScore 10000000 6183964726724345153541541252600214805396193639064666353425621704524169216 20523499 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1784.1 s3_b17_l8_k272_1797.2 (by decide)
private theorem s3_b17_l8_k272_1799 : OddCensus 6625676492918941235937365627785944434353064613283571092956023254847324160 120999962644799985977781466445918252639330649801696612602584929823497 ∧ GridScore 10000000 6625676492918941235937365627785944434353064613283571092956023254847324160 20523513 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1788.1 s3_b17_l8_k272_1798.2 (by decide)
private theorem s3_b17_l8_k272_1800 : OddCensus 7067388259113537318333190002971674063309935587502475832486424805170479104 128231891311500039685258143238507709415241900437060974102453828897489 ∧ GridScore 10000000 7067388259113537318333190002971674063309935587502475832486424805170479104 20523526 :=
  checked_bundle (m:=235) (d:=148) (J:=3) (z:=5) s3_b17_l8_k272_1788.1 s3_b17_l8_k272_1799.2 (by decide)
private theorem s3_b17_l8_k272_1801 : OddCensus 7950811791502729483124838753343133321223677535940285311547227905816788992 141103971055657606523507168672328209415766840523493685644966433197227 ∧ GridScore 10000000 7950811791502729483124838753343133321223677535940285311547227905816788992 20523549 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1787.1 s3_b17_l8_k272_1800.2 (by decide)
private theorem s3_b17_l8_k272_1802 : OddCensus 8834235323891921647916487503714592579137419484378094790608031006463098880 158082461633957527845172747945695911087966958576547070323916674044140 ∧ GridScore 10000000 8834235323891921647916487503714592579137419484378094790608031006463098880 20523569 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1788.1 s3_b17_l8_k272_1801.2 (by decide)
private theorem s3_b17_l8_k272_1803 : OddCensus 9717658856281113812708136254086051837051161432815904269668834107109408768 178230942624452199345662004618830339506547975574020751314004966083974 ∧ GridScore 10000000 9717658856281113812708136254086051837051161432815904269668834107109408768 20523588 :=
  checked_bundle (m:=239) (d:=150) (J:=3) (z:=5) s3_b17_l8_k272_1786.1 s3_b17_l8_k272_1802.2 (by decide)
private theorem s3_b17_l8_k272_1804 : OddCensus 10601082388670305977499785004457511094964903381253713748729637207755718656 181990592787450305891269215953288771326757855606200701365478538601917 ∧ GridScore 10000000 10601082388670305977499785004457511094964903381253713748729637207755718656 20523604 :=
  checked_bundle (m:=239) (d:=150) (J:=3) (z:=5) s3_b17_l8_k272_1787.1 s3_b17_l8_k272_1803.2 (by decide)
private theorem s3_b17_l8_k272_1805 : OddCensus 11484505921059498142291433754828970352878645329691523227790440308402028544 203475881771752357357079761628346399925200266368168501633157143415246 ∧ GridScore 10000000 11484505921059498142291433754828970352878645329691523227790440308402028544 20523619 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1791.1 s3_b17_l8_k272_1804.2 (by decide)
private theorem s3_b17_l8_k272_1806 : OddCensus 12367929453448690307083082505200429610792387278129332706851243409048338432 217776364740520290360314511518273163335637151950442327887271553673691 ∧ GridScore 10000000 12367929453448690307083082505200429610792387278129332706851243409048338432 20523633 :=
  checked_bundle (m:=238) (d:=150) (J:=3) (z:=5) s3_b17_l8_k272_1796.1 s3_b17_l8_k272_1805.2 (by decide)
private theorem s3_b17_l8_k272_1807 : OddCensus 13251352985837882471874731255571888868706129226567142185912046509694648320 232647285425705474743972413878077363826208714072669605663771218341880 ∧ GridScore 10000000 13251352985837882471874731255571888868706129226567142185912046509694648320 20523646 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1793.1 s3_b17_l8_k272_1806.2 (by decide)
private theorem s3_b17_l8_k272_1808 : OddCensus 14134776518227074636666380005943348126619871175004951664972849610340958208 248432620192520151698621656471276426555020553599786643863164347356329 ∧ GridScore 10000000 14134776518227074636666380005943348126619871175004951664972849610340958208 20523658 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1793.1 s3_b17_l8_k272_1807.2 (by decide)
private theorem s3_b17_l8_k272_1809 : OddCensus 15901623583005458966249677506686266642447355071880570623094455811633577984 276899884762896034205253667067659282544194799384408458771867274593655 ∧ GridScore 10000000 15901623583005458966249677506686266642447355071880570623094455811633577984 20523680 :=
  checked_bundle (m:=238) (d:=150) (J:=3) (z:=5) s3_b17_l8_k272_1800.1 s3_b17_l8_k272_1808.2 (by decide)
private theorem s3_b17_l8_k272_1810 : OddCensus 17668470647783843295832975007429185158274838968756189581216062012926197760 314406412000798299881544595979911179587563362908303409055705465188631 ∧ GridScore 10000000 17668470647783843295832975007429185158274838968756189581216062012926197760 20523700 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1796.1 s3_b17_l8_k272_1809.2 (by decide)
private theorem s3_b17_l8_k272_1811 : OddCensus 19435317712562227625416272508172103674102322865631808539337668214218817536 326441996972896640324018285237757870721697705160161417098930833525200 ∧ GridScore 10000000 19435317712562227625416272508172103674102322865631808539337668214218817536 20523717 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1798.1 s3_b17_l8_k272_1810.2 (by decide)
private theorem s3_b17_l8_k272_1812 : OddCensus 21202164777340611954999570008915022189929806762507427497459274415511437312 341440996872118914260923271595794330603359107669503341323083293351387 ∧ GridScore 10000000 21202164777340611954999570008915022189929806762507427497459274415511437312 20523732 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1800.1 s3_b17_l8_k272_1811.2 (by decide)
private theorem s3_b17_l8_k272_1813 : OddCensus 22969011842118996284582867509657940705757290659383046455580880616804057088 401232932801546191125655290362557699199977323995041978318125134628223 ∧ GridScore 10000000 22969011842118996284582867509657940705757290659383046455580880616804057088 20523747 :=
  checked_bundle (m:=238) (d:=150) (J:=3) (z:=5) s3_b17_l8_k272_1803.1 s3_b17_l8_k272_1812.2 (by decide)
private theorem s3_b17_l8_k272_1814 : OddCensus 24735858906897380614166165010400859221584774556258665413702486818096676864 428153251880978901823593752509289901262666851452284699890923280172020 ∧ GridScore 10000000 24735858906897380614166165010400859221584774556258665413702486818096676864 20523761 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1800.1 s3_b17_l8_k272_1813.2 (by decide)
private theorem s3_b17_l8_k272_1815 : OddCensus 26502705971675764943749462511143777737412258453134284371824093019389296640 451255870857412348223738968010265688473455097947080976082179552908856 ∧ GridScore 10000000 26502705971675764943749462511143777737412258453134284371824093019389296640 20523774 :=
  checked_bundle (m:=238) (d:=150) (J:=3) (z:=5) s3_b17_l8_k272_1805.1 s3_b17_l8_k272_1814.2 (by decide)
private theorem s3_b17_l8_k272_1816 : OddCensus 28269553036454149273332760011886696253239742350009903329945699220681916416 487906690993283027115260797070518371772315183487747309633056581574564 ∧ GridScore 10000000 28269553036454149273332760011886696253239742350009903329945699220681916416 20523786 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1801.1 s3_b17_l8_k272_1815.2 (by decide)
private theorem s3_b17_l8_k272_1817 : OddCensus 31803247166010917932499355013372533284894710143761141246188911623267155968 535027782309542322972230651758972524266828057173288708853066467371641 ∧ GridScore 10000000 31803247166010917932499355013372533284894710143761141246188911623267155968 20523808 :=
  checked_bundle (m:=239) (d:=150) (J:=3) (z:=5) s3_b17_l8_k272_1800.1 s3_b17_l8_k272_1816.2 (by decide)
private theorem s3_b17_l8_k272_1818 : OddCensus 35336941295567686591665950014858370316549677937512379162432124025852395520 608194631491446583666798765969663465004677522838360732749093021992040 ∧ GridScore 10000000 35336941295567686591665950014858370316549677937512379162432124025852395520 20523828 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1804.1 s3_b17_l8_k272_1817.2 (by decide)
private theorem s3_b17_l8_k272_1819 : OddCensus 38870635425124455250832545016344207348204645731263617078675336428437635072 644194575861758039511644768232846405711871566415327062328530482581487 ∧ GridScore 10000000 38870635425124455250832545016344207348204645731263617078675336428437635072 20523845 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1806.1 s3_b17_l8_k272_1818.2 (by decide)
private theorem s3_b17_l8_k272_1820 : OddCensus 42404329554681223909999140017830044379859613525014854994918548831022874624 674850831313757900849951913185849668931254968064671378304423276264125 ∧ GridScore 10000000 42404329554681223909999140017830044379859613525014854994918548831022874624 20523860 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1808.1 s3_b17_l8_k272_1819.2 (by decide)
private theorem s3_b17_l8_k272_1821 : OddCensus 45938023684237992569165735019315881411514581318766092911161761233608114176 771708181211375448901839677381379701850204360075099836568626709822170 ∧ GridScore 10000000 45938023684237992569165735019315881411514581318766092911161761233608114176 20523874 :=
  checked_bundle (m:=238) (d:=150) (J:=3) (z:=5) s3_b17_l8_k272_1811.1 s3_b17_l8_k272_1820.2 (by decide)
private theorem s3_b17_l8_k272_1822 : OddCensus 49471717813794761228332330020801718443169549112517330827404973636193353728 809922648664443220644416487960875835514487817465514376823440935728400 ∧ GridScore 10000000 49471717813794761228332330020801718443169549112517330827404973636193353728 20523887 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1809.1 s3_b17_l8_k272_1821.2 (by decide)
private theorem s3_b17_l8_k272_1823 : OddCensus 53005411943351529887498925022287555474824516906268568743648186038778593280 881469033435156162835367275829121091344510527595214726217511540872166 ∧ GridScore 10000000 53005411943351529887498925022287555474824516906268568743648186038778593280 20523899 :=
  checked_bundle (m:=239) (d:=150) (J:=3) (z:=5) s3_b17_l8_k272_1805.1 s3_b17_l8_k272_1822.2 (by decide)
private theorem s3_b17_l8_k272_1824 : OddCensus 56539106072908298546665520023773392506479484700019806659891398441363832832 955669279735927143255171098575218979883103899050441101345771822214962 ∧ GridScore 10000000 56539106072908298546665520023773392506479484700019806659891398441363832832 20523911 :=
  checked_bundle (m:=237) (d:=149) (J:=3) (z:=5) s3_b17_l8_k272_1809.1 s3_b17_l8_k272_1823.2 (by decide)
private theorem s3_b17_l8_k272_1825 : OddCensus 63606494332021835864998710026745066569789420287522282492377823246534311936 981068313553975537987918656667654194167710729366830442984971686713081 ∧ GridScore 10000000 63606494332021835864998710026745066569789420287522282492377823246534311936 20523931 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1812.1 s3_b17_l8_k272_1824.2 (by decide)
private theorem s3_b17_l8_k272_1826 : OddCensus 70673882591135373183331900029716740633099355875024758324864248051704791040 1147464802263712252140483239613060873358387549308590263590328260216866 ∧ GridScore 10000000 70673882591135373183331900029716740633099355875024758324864248051704791040 20523950 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1813.1 s3_b17_l8_k272_1825.2 (by decide)
private theorem s3_b17_l8_k272_1827 : OddCensus 77741270850248910501665090032688414696409291462527234157350672856875270144 1242640438631826542315445892275053393256233539776167849181700918134746 ∧ GridScore 10000000 77741270850248910501665090032688414696409291462527234157350672856875270144 20523966 :=
  checked_bundle (m:=242) (d:=152) (J:=3) (z:=5) s3_b17_l8_k272_1811.1 s3_b17_l8_k272_1826.2 (by decide)
private theorem s3_b17_l8_k272_1828 : OddCensus 84808659109362447819998280035660088759719227050029709989837097662045749248 1257639438531048816252350878633089853137894942285509773405853377960933 ∧ GridScore 10000000 84808659109362447819998280035660088759719227050029709989837097662045749248 20523980 :=
  checked_bundle (m:=242) (d:=152) (J:=3) (z:=5) s3_b17_l8_k272_1812.1 s3_b17_l8_k272_1827.2 (by decide)
private theorem s3_b17_l8_k272_1829 : OddCensus 91876047368475985138331470038631762823029162637532185822323522467216228352 1494468757332327258562723729366762319613355489719279361345899057414182 ∧ GridScore 10000000 91876047368475985138331470038631762823029162637532185822323522467216228352 20523994 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1817.1 s3_b17_l8_k272_1828.2 (by decide)
private theorem s3_b17_l8_k272_1830 : OddCensus 98943435627589522456664660041603436886339098225034661654809947272386707456 1597875491835625630166350494837930393227263557342466582746740550312636 ∧ GridScore 10000000 98943435627589522456664660041603436886339098225034661654809947272386707456 20524007 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1817.1 s3_b17_l8_k272_1829.2 (by decide)
private theorem s3_b17_l8_k272_1831 : OddCensus 106010823886703059774997850044575110949649033812537137487296372077557186560 1674240159294540956545124407756096570945263559000572568852240344261530 ∧ GridScore 10000000 106010823886703059774997850044575110949649033812537137487296372077557186560 20524019 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1818.1 s3_b17_l8_k272_1830.2 (by decide)
private theorem s3_b17_l8_k272_1832 : OddCensus 113078212145816597093331040047546785012958969400039613319782796882727665664 1816844656445161849677802974197922822246516206193760082041992537077926 ∧ GridScore 10000000 113078212145816597093331040047546785012958969400039613319782796882727665664 20524030 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1819.1 s3_b17_l8_k272_1831.2 (by decide)
private theorem s3_b17_l8_k272_1833 : OddCensus 127212988664043671729997420053490133139578840575044564984755646493068623872 1954105464677471148303942683329569396059958211459325581628200062987513 ∧ GridScore 10000000 127212988664043671729997420053490133139578840575044564984755646493068623872 20524050 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1820.1 s3_b17_l8_k272_1832.2 (by decide)
private theorem s3_b17_l8_k272_1834 : OddCensus 141347765182270746366663800059433481266198711750049516649728496103409582080 2260974101858696505247289777174910813186874274709162444903559721670961 ∧ GridScore 10000000 141347765182270746366663800059433481266198711750049516649728496103409582080 20524068 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1821.1 s3_b17_l8_k272_1833.2 (by decide)
private theorem s3_b17_l8_k272_1835 : OddCensus 155482541700497821003330180065376829392818582925054468314701345713750540288 2395437520558627859085431409888316991161248421994986324133120097394350 ∧ GridScore 10000000 155482541700497821003330180065376829392818582925054468314701345713750540288 20524084 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1824.1 s3_b17_l8_k272_1834.2 (by decide)
private theorem s3_b17_l8_k272_1836 : OddCensus 169617318218724895639996560071320177519438454100059419979674195324091498496 2420836554376676253818178967980752205445855252311375665772319961892469 ∧ GridScore 10000000 169617318218724895639996560071320177519438454100059419979674195324091498496 20524097 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1825.1 s3_b17_l8_k272_1835.2 (by decide)
private theorem s3_b17_l8_k272_1837 : OddCensus 183752094736951970276662940077263525646058325275064371644647044934432456704 2896752445322534343484699013175758547880615058465777785761163627469668 ∧ GridScore 10000000 183752094736951970276662940077263525646058325275064371644647044934432456704 20524111 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1825.1 s3_b17_l8_k272_1836.2 (by decide)
private theorem s3_b17_l8_k272_1838 : OddCensus 197886871255179044913329320083206873772678196450069323309619894544773414912 3006554816379854846456737376061877095454824198075032931580951599025112 ∧ GridScore 10000000 197886871255179044913329320083206873772678196450069323309619894544773414912 20524123 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1825.1 s3_b17_l8_k272_1837.2 (by decide)
private theorem s3_b17_l8_k272_1839 : OddCensus 212021647773406119549995700089150221899298067625074274974592744155114373120 3279555857869900997897134523185927085239559621633013935796622904755846 ∧ GridScore 10000000 212021647773406119549995700089150221899298067625074274974592744155114373120 20524135 :=
  checked_bundle (m:=240) (d:=151) (J:=3) (z:=5) s3_b17_l8_k272_1826.1 s3_b17_l8_k272_1838.2 (by decide)
private theorem s3_b17_l8_k272_1840 : OddCensus 226156424291633194186662080095093570025917938800079226639565593765455331328 3417291799765099889997741345602736870055111726702327607586875790730015 ∧ GridScore 10000000 226156424291633194186662080095093570025917938800079226639565593765455331328 20524146 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1828.1 s3_b17_l8_k272_1839.2 (by decide)
private theorem s3_b17_l8_k272_1841 : OddCensus 254425977328087343459994840106980266279157681150089129969511292986137247744 3729663638530765243962201477779540761771318233214849739233281940541719 ∧ GridScore 10000000 254425977328087343459994840106980266279157681150089129969511292986137247744 20524165 :=
  checked_bundle (m:=242) (d:=152) (J:=3) (z:=5) s3_b17_l8_k272_1825.1 s3_b17_l8_k272_1840.2 (by decide)
private theorem s3_b17_l8_k272_1842 : OddCensus 282695530364541492733327600118866962532397423500099033299456992206819164160 4354159348069966909110479864243595202229262970464612775880023556350277 ∧ GridScore 10000000 282695530364541492733327600118866962532397423500099033299456992206819164160 20524183 :=
  checked_bundle (m:=242) (d:=152) (J:=3) (z:=5) s3_b17_l8_k272_1826.1 s3_b17_l8_k272_1841.2 (by decide)
private theorem s3_b17_l8_k272_1843 : OddCensus 310965083400995642006660360130753658785637165850108936629402691427501080576 4678348150516794659664420448336553852592952530597568442720044069809697 ∧ GridScore 10000000 310965083400995642006660360130753658785637165850108936629402691427501080576 20524199 :=
  checked_bundle (m:=244) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1836.1 s3_b17_l8_k272_1842.2 (by decide)
private theorem s3_b17_l8_k272_1844 : OddCensus 339234636437449791279993120142640355038876908200118839959348390648182996992 4833641946322872579964463305955765418616247257348416027202896613346289 ∧ GridScore 10000000 339234636437449791279993120142640355038876908200118839959348390648182996992 20524212 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1833.1 s3_b17_l8_k272_1843.2 (by decide)
private theorem s3_b17_l8_k272_1845 : OddCensus 367504189473903940553325880154527051292116650550128743289294089868864913408 5617361744797511817524147961034592171018766745491308305718364438157139 ∧ GridScore 10000000 367504189473903940553325880154527051292116650550128743289294089868864913408 20524225 :=
  checked_bundle (m:=242) (d:=152) (J:=3) (z:=5) s3_b17_l8_k272_1829.1 s3_b17_l8_k272_1844.2 (by decide)
private theorem s3_b17_l8_k272_1846 : OddCensus 395773742510358089826658640166413747545356392900138646619239789089546829824 5860394703915448294822940555457655841382235582070525501871930409619431 ∧ GridScore 10000000 395773742510358089826658640166413747545356392900138646619239789089546829824 20524237 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1834.1 s3_b17_l8_k272_1845.2 (by decide)
private theorem s3_b17_l8_k272_1847 : OddCensus 424043295546812239099991400178300443798596135250148549949185488310228746240 6255232367589190466502262442942574183617942732080604729266090767309260 ∧ GridScore 10000000 424043295546812239099991400178300443798596135250148549949185488310228746240 20524248 :=
  checked_bundle (m:=242) (d:=152) (J:=3) (z:=5) s3_b17_l8_k272_1831.1 s3_b17_l8_k272_1846.2 (by decide)
private theorem s3_b17_l8_k272_1848 : OddCensus 452312848583266388373324160190187140051835877600158453279131187530910662656 6718597251112636648043022710117959774580072243861831096256533045030620 ∧ GridScore 10000000 452312848583266388373324160190187140051835877600158453279131187530910662656 20524258 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1836.1 s3_b17_l8_k272_1847.2 (by decide)
private theorem s3_b17_l8_k272_1849 : OddCensus 508851954656174686919989680213960532558315362300178259939022585972274495488 7216057167790636490975479947115052581715048627299413454123208453007832 ∧ GridScore 10000000 508851954656174686919989680213960532558315362300178259939022585972274495488 20524276 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1837.1 s3_b17_l8_k272_1848.2 (by decide)
private theorem s3_b17_l8_k272_1850 : OddCensus 565391060729082985466655200237733925064794847000198066598913984413638328320 8318744700749353503303045612781770124713065451938922215552341867883704 ∧ GridScore 10000000 565391060729082985466655200237733925064794847000198066598913984413638328320 20524293 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1839.1 s3_b17_l8_k272_1849.2 (by decide)
private theorem s3_b17_l8_k272_1851 : OddCensus 621930166801991284013320720261507317571274331700217873258805382855002161152 8610746907743383844741725664629133948753669384263012514836889187407433 ∧ GridScore 10000000 621930166801991284013320720261507317571274331700217873258805382855002161152 20524307 :=
  checked_bundle (m:=245) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1836.1 s3_b17_l8_k272_1850.2 (by decide)
private theorem s3_b17_l8_k272_1852 : OddCensus 678469272874899582559986240285280710077753816400237679918696781296365993984 9086662798689241934408245709824140291188429190417414634825732852984632 ∧ GridScore 10000000 678469272874899582559986240285280710077753816400237679918696781296365993984 20524320 :=
  checked_bundle (m:=245) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1837.1 s3_b17_l8_k272_1851.2 (by decide)
private theorem s3_b17_l8_k272_1853 : OddCensus 735008378947807881106651760309054102584233301100257486578588179737729826816 10833116431772120130346651265152536252980913323715066278423090794657523 ∧ GridScore 10000000 735008378947807881106651760309054102584233301100257486578588179737729826816 20524333 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1842.1 s3_b17_l8_k272_1852.2 (by decide)
private theorem s3_b17_l8_k272_1854 : OddCensus 791547485020716179653317280332827495090712785800277293238479578179093659648 11531456526451328734995844229006998793919769007904158651938933189847204 ∧ GridScore 10000000 791547485020716179653317280332827495090712785800277293238479578179093659648 20524345 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1842.1 s3_b17_l8_k272_1853.2 (by decide)
private theorem s3_b17_l8_k272_1855 : OddCensus 848086591093624478199982800356600887597192270500297099898370976620457492480 11877189354630298238815722004902043908983675145320294556656785445706637 ∧ GridScore 10000000 848086591093624478199982800356600887597192270500297099898370976620457492480 20524356 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1843.1 s3_b17_l8_k272_1854.2 (by decide)
private theorem s3_b17_l8_k272_1856 : OddCensus 904625697166532776746648320380374280103671755200316906558262375061821325312 12752367270847726517030895018177804480646042133543414752533312126832923 ∧ GridScore 10000000 904625697166532776746648320380374280103671755200316906558262375061821325312 20524366 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1844.1 s3_b17_l8_k272_1855.2 (by decide)
private theorem s3_b17_l8_k272_1857 : OddCensus 1017703909312349373839979360427921065116630724600356519878045171944548990976 14255971189733716112505709828913180238687633883158579642442454089233467 ∧ GridScore 10000000 1017703909312349373839979360427921065116630724600356519878045171944548990976 20524384 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1845.1 s3_b17_l8_k272_1856.2 (by decide)
private theorem s3_b17_l8_k272_1858 : OddCensus 1130782121458165970933310400475467850129589694000396133197827968827276656640 16312066027615953724048147430332173797864737815409241050899696951164963 ∧ GridScore 10000000 1130782121458165970933310400475467850129589694000396133197827968827276656640 20524401 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1847.1 s3_b17_l8_k272_1857.2 (by decide)
private theorem s3_b17_l8_k272_1859 : OddCensus 1243860333603982568026641440523014635142548663400435746517610765710004322304 16937839083566906172119738074743759364931536469263338728631265554218884 ∧ GridScore 10000000 1243860333603982568026641440523014635142548663400435746517610765710004322304 20524415 :=
  checked_bundle (m:=246) (d:=155) (J:=3) (z:=5) s3_b17_l8_k272_1849.1 s3_b17_l8_k272_1858.2 (by decide)
private theorem s3_b17_l8_k272_1860 : OddCensus 1356938545749799165119972480570561420155507632800475359837393562592731987968 17997182451530926999371241354331355657634395009394582003847502889187067 ∧ GridScore 10000000 1356938545749799165119972480570561420155507632800475359837393562592731987968 20524428 :=
  checked_bundle (m:=245) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1845.1 s3_b17_l8_k272_1859.2 (by decide)
private theorem s3_b17_l8_k272_1861 : OddCensus 1470016757895615762213303520618108205168466602200514973157176359475459653632 21241880242442588164222133005277766742550699882887914738292059419791933 ∧ GridScore 10000000 1470016757895615762213303520618108205168466602200514973157176359475459653632 20524441 :=
  checked_bundle (m:=245) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1846.1 s3_b17_l8_k272_1860.2 (by decide)
private theorem s3_b17_l8_k272_1862 : OddCensus 1583094970041432359306634560665654990181425571600554586476959156358187319296 21730008251005959443811129184563528541887478061959696851927513831096670 ∧ GridScore 10000000 1583094970041432359306634560665654990181425571600554586476959156358187319296 20524452 :=
  checked_bundle (m:=245) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1847.1 s3_b17_l8_k272_1861.2 (by decide)
private theorem s3_b17_l8_k272_1863 : OddCensus 1696173182187248956399965600713201775194384541000594199796741953240914984960 23008429315970391003044328777760114061535114613708464742710371939201313 ∧ GridScore 10000000 1696173182187248956399965600713201775194384541000594199796741953240914984960 20524462 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1851.1 s3_b17_l8_k272_1862.2 (by decide)
private theorem s3_b17_l8_k272_1864 : OddCensus 1809251394333065553493296640760748560207343510400633813116524750123642650624 24902569422006808055275171942466131950547802365524231847608732137557887 ∧ GridScore 10000000 1809251394333065553493296640760748560207343510400633813116524750123642650624 20524472 :=
  checked_bundle (m:=243) (d:=153) (J:=3) (z:=5) s3_b17_l8_k272_1852.1 s3_b17_l8_k272_1863.2 (by decide)
private theorem s3_b17_l8_k272_1865 : OddCensus 2035407818624698747679958720855842130233261449200713039756090343889097981952 26888475760849476276073685702726915354636507847793832762746049544428596 ∧ GridScore 10000000 2035407818624698747679958720855842130233261449200713039756090343889097981952 20524489 :=
  checked_bundle (m:=245) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1850.1 s3_b17_l8_k272_1864.2 (by decide)
private theorem s3_b17_l8_k272_1866 : OddCensus 2261564242916331941866620800950935700259179388000792266395655937654553313280 30275433144526860412974139102898470050331018846093741486562881476709807 ∧ GridScore 10000000 2261564242916331941866620800950935700259179388000792266395655937654553313280 20524504 :=
  checked_bundle (m:=245) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1851.1 s3_b17_l8_k272_1865.2 (by decide)
private theorem s3_b17_l8_k272_1867 : OddCensus 2487720667207965136053282881046029270285097326800871493035221531420008644608 33699535021286255474794226084170593805120609567086430191458568291655571 ∧ GridScore 10000000 2487720667207965136053282881046029270285097326800871493035221531420008644608 20524518 :=
  checked_bundle (m:=246) (d:=155) (J:=3) (z:=5) s3_b17_l8_k272_1857.1 s3_b17_l8_k272_1866.2 (by decide)
private theorem s3_b17_l8_k272_1868 : OddCensus 2713877091499598330239944961141122840311015265600950719674787125185463975936 34899433224317800770472842567788170605150288504690284798623098256024994 ∧ GridScore 10000000 2713877091499598330239944961141122840311015265600950719674787125185463975936 20524530 :=
  checked_bundle (m:=247) (d:=155) (J:=3) (z:=5) s3_b17_l8_k272_1850.1 s3_b17_l8_k272_1867.2 (by decide)
private theorem s3_b17_l8_k272_1869 : OddCensus 2940033515791231524426607041236216410336933204401029946314352718950919307264 39386053116601512894151804363924716638804932601686524472729494704664542 ∧ GridScore 10000000 2940033515791231524426607041236216410336933204401029946314352718950919307264 20524542 :=
  checked_bundle (m:=245) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1854.1 s3_b17_l8_k272_1868.2 (by decide)
private theorem s3_b17_l8_k272_1870 : OddCensus 3166189940082864718613269121331309980362851143201109172953918312716374638592 42301637240971601202231886673403122615675614614304395190117645642214697 ∧ GridScore 10000000 3166189940082864718613269121331309980362851143201109172953918312716374638592 20524553 :=
  checked_bundle (m:=246) (d:=155) (J:=3) (z:=5) s3_b17_l8_k272_1860.1 s3_b17_l8_k272_1869.2 (by decide)
private theorem s3_b17_l8_k272_1871 : OddCensus 3392346364374497912799931201426403550388769082001188399593483906481829969920 43701919037681264471648628501419713197185112793301598997856158254407743 ∧ GridScore 10000000 3392346364374497912799931201426403550388769082001188399593483906481829969920 20524563 :=
  checked_bundle (m:=245) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1856.1 s3_b17_l8_k272_1870.2 (by decide)
private theorem s3_b17_l8_k272_1872 : OddCensus 3618502788666131106986593281521497120414687020801267626233049500247285301248 48300478133250607862585216660479279826880611608892582312297584829565769 ∧ GridScore 10000000 3618502788666131106986593281521497120414687020801267626233049500247285301248 20524572 :=
  checked_bundle (m:=245) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1857.1 s3_b17_l8_k272_1871.2 (by decide)
private theorem s3_b17_l8_k272_1873 : OddCensus 4070815637249397495359917441711684260466522898401426079512180687778195963904 52173775063299200046477103160646234411184578139600240566234543242834469 ∧ GridScore 10000000 4070815637249397495359917441711684260466522898401426079512180687778195963904 20524589 :=
  checked_bundle (m:=246) (d:=155) (J:=3) (z:=5) s3_b17_l8_k272_1863.1 s3_b17_l8_k272_1872.2 (by decide)
private theorem s3_b17_l8_k272_1874 : OddCensus 4523128485832663883733241601901871400518358776001584532791311875309106626560 58928806127223751939280075389166605691805509812397970308386931991796569 ∧ GridScore 10000000 4523128485832663883733241601901871400518358776001584532791311875309106626560 20524604 :=
  checked_bundle (m:=246) (d:=155) (J:=3) (z:=5) s3_b17_l8_k272_1864.1 s3_b17_l8_k272_1873.2 (by decide)
private theorem s3_b17_l8_k272_1875 : OddCensus 4975441334415930272106565762092058540570194653601742986070443062840017289216 63545905536362331134348473651705338841473638026182377505777863346009030 ∧ GridScore 10000000 4975441334415930272106565762092058540570194653601742986070443062840017289216 20524617 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1862.1 s3_b17_l8_k272_1874.2 (by decide)
private theorem s3_b17_l8_k272_1876 : OddCensus 5427754182999196660479889922282245680622030531201901439349574250370927951872 64824326601326762693581673244901924361121274577931145396560721454113673 ∧ GridScore 10000000 5427754182999196660479889922282245680622030531201901439349574250370927951872 20524628 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1863.1 s3_b17_l8_k272_1875.2 (by decide)
private theorem s3_b17_l8_k272_1877 : OddCensus 5880067031582463048853214082472432820673866408802059892628705437901838614528 77345911086416698654213375162598120774556734220462725607267342807116438 ∧ GridScore 10000000 5880067031582463048853214082472432820673866408802059892628705437901838614528 20524639 :=
  checked_bundle (m:=245) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1862.1 s3_b17_l8_k272_1876.2 (by decide)
private theorem s3_b17_l8_k272_1878 : OddCensus 6332379880165729437226538242662619960725702286402218345907836625432749277184 81812577672954113116818022395919740622959348867249014808823779581593471 ∧ GridScore 10000000 6332379880165729437226538242662619960725702286402218345907836625432749277184 20524649 :=
  checked_bundle (m:=245) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1863.1 s3_b17_l8_k272_1877.2 (by decide)
private theorem s3_b17_l8_k272_1879 : OddCensus 6784692728748995825599862402852807100777538164002376799186967812963659939840 83508342803199149176194133205931704521232727714509911171163383762080254 ∧ GridScore 10000000 6784692728748995825599862402852807100777538164002376799186967812963659939840 20524658 :=
  checked_bundle (m:=246) (d:=155) (J:=3) (z:=5) s3_b17_l8_k272_1868.1 s3_b17_l8_k272_1878.2 (by decide)
private theorem s3_b17_l8_k272_1880 : OddCensus 7237005577332262213973186563042994240829374041602535252466099000494570602496 92855853653370996140445224065882603946495615732488113482523808761325328 ∧ GridScore 10000000 7237005577332262213973186563042994240829374041602535252466099000494570602496 20524667 :=
  checked_bundle (m:=246) (d:=155) (J:=3) (z:=5) s3_b17_l8_k272_1869.1 s3_b17_l8_k272_1879.2 (by decide)
private theorem s3_b17_l8_k272_1881 : OddCensus 8141631274498794990719834883423368520933045796802852159024361375556391927808 102032610532338882558514177267191953896484039845085150644904500861674055 ∧ GridScore 10000000 8141631274498794990719834883423368520933045796802852159024361375556391927808 20524683 :=
  checked_bundle (m:=246) (d:=155) (J:=3) (z:=5) s3_b17_l8_k272_1871.1 s3_b17_l8_k272_1880.2 (by decide)
private theorem s3_b17_l8_k272_1882 : OddCensus 9046256971665327767466483203803742801036717552003169065582623750618213253120 116207810956896976694118718125356879674217649963282806250890811955471281 ∧ GridScore 10000000 9046256971665327767466483203803742801036717552003169065582623750618213253120 20524698 :=
  checked_bundle (m:=246) (d:=155) (J:=3) (z:=5) s3_b17_l8_k272_1872.1 s3_b17_l8_k272_1881.2 (by decide)
private theorem s3_b17_l8_k272_1883 : OddCensus 9950882668831860544213131524184117081140389307203485972140886125680034578432 124568581104470879661915067430216070869959599978280455646428404357440583 ∧ GridScore 10000000 9950882668831860544213131524184117081140389307203485972140886125680034578432 20524711 :=
  checked_bundle (m:=249) (d:=157) (J:=3) (z:=5) s3_b17_l8_k272_1874.1 s3_b17_l8_k272_1882.2 (by decide)
private theorem s3_b17_l8_k272_1884 : OddCensus 10855508365998393320959779844564491361244061062403802878699148500741855903744 127333713608394007852723317435703333796357432721746960305556857284232463 ∧ GridScore 10000000 10855508365998393320959779844564491361244061062403802878699148500741855903744 20524722 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1871.1 s3_b17_l8_k272_1883.2 (by decide)
private theorem s3_b17_l8_k272_1885 : OddCensus 11760134063164926097706428164944865641347732817604119785257410875803677229056 150625068424888984043393953864749803123562361923458040048747607088726567 ∧ GridScore 10000000 11760134063164926097706428164944865641347732817604119785257410875803677229056 20524733 :=
  checked_bundle (m:=245) (d:=154) (J:=3) (z:=5) s3_b17_l8_k272_1870.1 s3_b17_l8_k272_1884.2 (by decide)
private theorem s3_b17_l8_k272_1886 : OddCensus 12664759760331458874453076485325239921451404572804436691815673250865498554368 156713518276690129272820464328500760160149978050156942200860417030115369 ∧ GridScore 10000000 12664759760331458874453076485325239921451404572804436691815673250865498554368 20524743 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1873.1 s3_b17_l8_k272_1885.2 (by decide)
private theorem s3_b17_l8_k272_1887 : OddCensus 13569385457497991651199724805705614201555076328004753598373935625927319879680 162042145759089459505024254521188992193286152997570398141641292466224193 ∧ GridScore 10000000 13569385457497991651199724805705614201555076328004753598373935625927319879680 20524752 :=
  checked_bundle (m:=246) (d:=155) (J:=3) (z:=5) s3_b17_l8_k272_1876.1 s3_b17_l8_k272_1886.2 (by decide)
private theorem s3_b17_l8_k272_1888 : OddCensus 14474011154664524427946373126085988481658748083205070504932198000989141204992 181968005269069840760146621267505902288463862963333639178225592310546275 ∧ GridScore 10000000 14474011154664524427946373126085988481658748083205070504932198000989141204992 20524761 :=
  checked_bundle (m:=249) (d:=157) (J:=3) (z:=5) s3_b17_l8_k272_1879.1 s3_b17_l8_k272_1887.2 (by decide)
private theorem s3_b17_l8_k272_1889 : OddCensus 16283262548997589981439669766846737041866091593605704318048722751112783855616 188993597392431446205960507053130769740232117918850419467328911890746110 ∧ GridScore 10000000 16283262548997589981439669766846737041866091593605704318048722751112783855616 20524776 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1875.1 s3_b17_l8_k272_1888.2 (by decide)
private theorem s3_b17_l8_k272_1890 : OddCensus 18092513943330655534932966407607485602073435104006338131165247501236426506240 211179967100074063610462378879898260409672834452710527685036944756306933 ∧ GridScore 10000000 18092513943330655534932966407607485602073435104006338131165247501236426506240 20524789 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1876.1 s3_b17_l8_k272_1889.2 (by decide)
private theorem s3_b17_l8_k272_1891 : OddCensus 19901765337663721088426263048368234162280778614406971944281772251360069156864 238579765885886426830503951584758235975294366698992941842699298796075617 ∧ GridScore 10000000 19901765337663721088426263048368234162280778614406971944281772251360069156864 20524801 :=
  checked_bundle (m:=250) (d:=157) (J:=3) (z:=5) s3_b17_l8_k272_1874.1 s3_b17_l8_k272_1890.2 (by decide)
private theorem s3_b17_l8_k272_1892 : OddCensus 21711016731996786641919559689128982722488122124807605757398297001483711807488 243196865295025006025572349847296969124962494912777349040090230150288078 ∧ GridScore 10000000 21711016731996786641919559689128982722488122124807605757398297001483711807488 20524812 :=
  checked_bundle (m:=250) (d:=157) (J:=3) (z:=5) s3_b17_l8_k272_1875.1 s3_b17_l8_k272_1891.2 (by decide)
private theorem s3_b17_l8_k272_1893 : OddCensus 23520268126329852195412856329889731282695465635208239570514821751607354458112 281027391437474668747863274168020750294633335571490176424850381578430948 ∧ GridScore 10000000 23520268126329852195412856329889731282695465635208239570514821751607354458112 20524822 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1880.1 s3_b17_l8_k272_1892.2 (by decide)
private theorem s3_b17_l8_k272_1894 : OddCensus 25329519520662917748906152970650479842902809145608873383631346501730997108736 310483346125893998683920584565954401135556093090613326059767514412574571 ∧ GridScore 10000000 25329519520662917748906152970650479842902809145608873383631346501730997108736 20524832 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1881.1 s3_b17_l8_k272_1893.2 (by decide)
private theorem s3_b17_l8_k272_1895 : OddCensus 27138770914995983302399449611411228403110152656009507196747871251854639759360 311112096959120741011200899602901005394414839666198553914156248436235855 ∧ GridScore 10000000 27138770914995983302399449611411228403110152656009507196747871251854639759360 20524841 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1881.1 s3_b17_l8_k272_1894.2 (by decide)
private theorem s3_b17_l8_k272_1896 : OddCensus 28948022309329048855892746252171976963317496166410141009864396001978282409984 346195246026357020992074112694636836321941529766507549847067734287489261 ∧ GridScore 10000000 28948022309329048855892746252171976963317496166410141009864396001978282409984 20524849 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1882.1 s3_b17_l8_k272_1895.2 (by decide)
private theorem s3_b17_l8_k272_1897 : OddCensus 32566525097995179962879339533693474083732183187211408636097445502225567711232 375463964816609109805139134233066932667476559763616539569530501446914743 ∧ GridScore 10000000 32566525097995179962879339533693474083732183187211408636097445502225567711232 20524864 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1883.1 s3_b17_l8_k272_1896.2 (by decide)
private theorem s3_b17_l8_k272_1898 : OddCensus 36185027886661311069865932815214971204146870208012676262330495002472853012480 418732809812796393235182979196803897863771433499439118150474065170500159 ∧ GridScore 10000000 36185027886661311069865932815214971204146870208012676262330495002472853012480 20524877 :=
  checked_bundle (m:=249) (d:=157) (J:=3) (z:=5) s3_b17_l8_k272_1889.1 s3_b17_l8_k272_1897.2 (by decide)
private theorem s3_b17_l8_k272_1899 : OddCensus 39803530675327442176852526096736468324561557228813943888563544502720138313728 444505644521053962994275675802700270228888038419970413651213895052636513 ∧ GridScore 10000000 39803530675327442176852526096736468324561557228813943888563544502720138313728 20524889 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1887.1 s3_b17_l8_k272_1898.2 (by decide)
private theorem s3_b17_l8_k272_1900 : OddCensus 43422033463993573283839119378257965444976244249615211514796594002967423614976 471457096154395949695211928334642047775834003341250434976901514477158430 ∧ GridScore 10000000 43422033463993573283839119378257965444976244249615211514796594002967423614976 20524899 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1889.1 s3_b17_l8_k272_1899.2 (by decide)
private theorem s3_b17_l8_k272_1901 : OddCensus 47040536252659704390825712659779462565390931270416479141029643503214708916224 538575852692637080777429814032019562426655900659248533061276855795686141 ∧ GridScore 10000000 47040536252659704390825712659779462565390931270416479141029643503214708916224 20524909 :=
  checked_bundle (m:=249) (d:=157) (J:=3) (z:=5) s3_b17_l8_k272_1892.1 s3_b17_l8_k272_1900.2 (by decide)
private theorem s3_b17_l8_k272_1902 : OddCensus 50659039041325835497812305941300959685805618291217746767262693003461994217472 586244621603316977266065279490977967586300637578965885678907232282413530 ∧ GridScore 10000000 50659039041325835497812305941300959685805618291217746767262693003461994217472 20524918 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1889.1 s3_b17_l8_k272_1901.2 (by decide)
private theorem s3_b17_l8_k272_1903 : OddCensus 54277541829991966604798899222822456806220305312019014393495742503709279518720 607152570245995163111333951724548872736093717561077226005832407039869710 ∧ GridScore 10000000 54277541829991966604798899222822456806220305312019014393495742503709279518720 20524926 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1889.1 s3_b17_l8_k272_1902.2 (by decide)
private theorem s3_b17_l8_k272_1904 : OddCensus 57896044618658097711785492504343953926634992332820282019728792003956564819968 662275014028833182064381083507025153028697194832592965107058202675694097 ∧ GridScore 10000000 57896044618658097711785492504343953926634992332820282019728792003956564819968 20524934 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1891.1 s3_b17_l8_k272_1903.2 (by decide)
private theorem s3_b17_l8_k272_1905 : OddCensus 65133050195990359925758679067386948167464366374422817272194891004451135422464 727946476668419470879632135639905660590698688578635334070266012303583254 ∧ GridScore 10000000 65133050195990359925758679067386948167464366374422817272194891004451135422464 20524948 :=
  checked_bundle (m:=250) (d:=157) (J:=3) (z:=5) s3_b17_l8_k272_1889.1 s3_b17_l8_k272_1904.2 (by decide)
private theorem s3_b17_l8_k272_1906 : OddCensus 72370055773322622139731865630429942408293740416025352524660990004945706024960 807711478647336023847826500153711408169375654429783537867069948601604938 ∧ GridScore 10000000 72370055773322622139731865630429942408293740416025352524660990004945706024960 20524961 :=
  checked_bundle (m:=248) (d:=156) (J:=3) (z:=5) s3_b17_l8_k272_1892.1 s3_b17_l8_k272_1905.2 (by decide)
private theorem s3_b17_l8_k272_1907 : OddCensus 79607061350654884353705052193472936649123114457627887777127089005440276627456 876039094483049747989703742165923561465618610510998584933301453609060495 ∧ GridScore 10000000 79607061350654884353705052193472936649123114457627887777127089005440276627456 20524973 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1895.1 s3_b17_l8_k272_1906.2 (by decide)
private theorem s3_b17_l8_k272_1908 : OddCensus 86844066927987146567678238756515930889952488499230423029593188005934847229952 940390962340538116783641976796089488738680330608416570588675706619739383 ∧ GridScore 10000000 86844066927987146567678238756515930889952488499230423029593188005934847229952 20524983 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1897.1 s3_b17_l8_k272_1907.2 (by decide)
private theorem s3_b17_l8_k272_1909 : OddCensus 94081072505319408781651425319558925130781862540832958282059287006429417832448 1051626184209007043036079792727459305400662350902454720944495880769543794 ∧ GridScore 10000000 94081072505319408781651425319558925130781862540832958282059287006429417832448 20524993 :=
  checked_bundle (m:=250) (d:=157) (J:=3) (z:=5) s3_b17_l8_k272_1892.1 s3_b17_l8_k272_1908.2 (by decide)
private theorem s3_b17_l8_k272_1910 : OddCensus 101318078082651670995624611882601919371611236582435493534525386006923988434944 1124891556717707651958311532400582092952776147055439156924405571636530959 ∧ GridScore 10000000 101318078082651670995624611882601919371611236582435493534525386006923988434944 20525002 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1898.1 s3_b17_l8_k272_1909.2 (by decide)
private theorem s3_b17_l8_k272_1911 : OddCensus 108555083659983933209597798445644913612440610624038028786991485007418559037440 1208738144919207373140039965543912552553000377523588183731329348433969811 ∧ GridScore 10000000 108555083659983933209597798445644913612440610624038028786991485007418559037440 20525010 :=
  checked_bundle (m:=250) (d:=157) (J:=3) (z:=5) s3_b17_l8_k272_1894.1 s3_b17_l8_k272_1910.2 (by decide)
private theorem s3_b17_l8_k272_1912 : OddCensus 115792089237316195423570985008687907853269984665640564039457584007913129639936 1287658673700263633869847471826410891501840612083336662993742441723691189 ∧ GridScore 10000000 115792089237316195423570985008687907853269984665640564039457584007913129639936 20525018 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1899.1 s3_b17_l8_k272_1911.2 (by decide)
private theorem s3_b17_l8_k272_1913 : OddCensus 130266100391980719851517358134773896334928732748845634544389782008902270844928 1385966348978530591245184077876553396533461556926448579589994663554923101 ∧ GridScore 10000000 130266100391980719851517358134773896334928732748845634544389782008902270844928 20525032 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1901.1 s3_b17_l8_k272_1912.2 (by decide)
private theorem s3_b17_l8_k272_1914 : OddCensus 144740111546645244279463731260859884816587480832050705049321980009891412049920 1574866867270192739478445253976267440710907236557365939962411341334856650 ∧ GridScore 10000000 144740111546645244279463731260859884816587480832050705049321980009891412049920 20525045 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1902.1 s3_b17_l8_k272_1913.2 (by decide)
private theorem s3_b17_l8_k272_1915 : OddCensus 159214122701309768707410104386945873298246228915255775554254178010880553254912 1685552038090863039026381262306837904435841258038636240677682955602022004 ∧ GridScore 10000000 159214122701309768707410104386945873298246228915255775554254178010880553254912 20525056 :=
  checked_bundle (m:=253) (d:=159) (J:=3) (z:=5) s3_b17_l8_k272_1900.1 s3_b17_l8_k272_1914.2 (by decide)
private theorem s3_b17_l8_k272_1916 : OddCensus 173688133855974293135356477513031861779904976998460846059186376011869694459904 1752670794629104170108599148004215419086663155356634338762058296920549715 ∧ GridScore 10000000 173688133855974293135356477513031861779904976998460846059186376011869694459904 20525066 :=
  checked_bundle (m:=253) (d:=159) (J:=3) (z:=5) s3_b17_l8_k272_1901.1 s3_b17_l8_k272_1915.2 (by decide)
private theorem s3_b17_l8_k272_1917 : OddCensus 188162145010638817563302850639117850261563725081665916564118574012858835664896 1999032221097259736581263531406706411750907172979435403863342723942438694 ∧ GridScore 10000000 188162145010638817563302850639117850261563725081665916564118574012858835664896 20525075 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1905.1 s3_b17_l8_k272_1916.2 (by decide)
private theorem s3_b17_l8_k272_1918 : OddCensus 202636156165303341991249223765203838743222473164870987069050772013847976869888 2215791505350474701701901138740444585513531998937949818228743700445484254 ∧ GridScore 10000000 202636156165303341991249223765203838743222473164870987069050772013847976869888 20525084 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1906.1 s3_b17_l8_k272_1917.2 (by decide)
private theorem s3_b17_l8_k272_1919 : OddCensus 217110167319967866419195596891289827224881221248076057573982970014837118074880 2288356588292872265435960848573479951643628037622998662481164466541122095 ∧ GridScore 10000000 217110167319967866419195596891289827224881221248076057573982970014837118074880 20525092 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1907.1 s3_b17_l8_k272_1918.2 (by decide)
private theorem s3_b17_l8_k272_1920 : OddCensus 231584178474632390847141970017375815706539969331281128078915168015826259279872 2429588337673854517180586559214235590661428980334198670235950767834328255 ∧ GridScore 10000000 231584178474632390847141970017375815706539969331281128078915168015826259279872 20525099 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1907.1 s3_b17_l8_k272_1919.2 (by decide)
private theorem s3_b17_l8_k272_1921 : OddCensus 260532200783961439703034716269547792669857465497691269088779564017804541689856 2746407176780794063971588320416526973614273663436854814001931496288017714 ∧ GridScore 10000000 260532200783961439703034716269547792669857465497691269088779564017804541689856 20525113 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1909.1 s3_b17_l8_k272_1920.2 (by decide)
private theorem s3_b17_l8_k272_1922 : OddCensus 289480223093290488558927462521719769633174961664101410098643960019782824099840 3097898580944775336790889013550337826368136262408405468305224528653234915 ∧ GridScore 10000000 289480223093290488558927462521719769633174961664101410098643960019782824099840 20525125 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1910.1 s3_b17_l8_k272_1921.2 (by decide)
private theorem s3_b17_l8_k272_1923 : OddCensus 318428245402619537414820208773891746596492457830511551108508356021761106509824 3293835672410203745840514172429844562610026547453710882753131688541374183 ∧ GridScore 10000000 318428245402619537414820208773891746596492457830511551108508356021761106509824 20525136 :=
  checked_bundle (m:=254) (d:=160) (J:=3) (z:=5) s3_b17_l8_k272_1913.1 s3_b17_l8_k272_1922.2 (by decide)
private theorem s3_b17_l8_k272_1924 : OddCensus 347376267711948586270712955026063723559809953996921692118372752023739388919808 3479816068081941221698418460671851018720676860297226332346058763019270942 ∧ GridScore 10000000 347376267711948586270712955026063723559809953996921692118372752023739388919808 20525146 :=
  checked_bundle (m:=253) (d:=159) (J:=3) (z:=5) s3_b17_l8_k272_1909.1 s3_b17_l8_k272_1923.2 (by decide)
private theorem s3_b17_l8_k272_1925 : OddCensus 376324290021277635126605701278235700523127450163331833128237148025717671329792 3923900370729527283056264401589331686020025443124214921989958825744451697 ∧ GridScore 10000000 376324290021277635126605701278235700523127450163331833128237148025717671329792 20525155 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1913.1 s3_b17_l8_k272_1924.2 (by decide)
private theorem s3_b17_l8_k272_1926 : OddCensus 405272312330606683982498447530407677486444946329741974138101544027695953739776 4243975499760375096467963300474402194203018514267052697983282951246128746 ∧ GridScore 10000000 405272312330606683982498447530407677486444946329741974138101544027695953739776 20525164 :=
  checked_bundle (m:=253) (d:=159) (J:=3) (z:=5) s3_b17_l8_k272_1911.1 s3_b17_l8_k272_1925.2 (by decide)
private theorem s3_b17_l8_k272_1927 : OddCensus 434220334639935732838391193782579654449762442496152115147965940029674236149760 4510187025710508073918895475121950684791860112262636395773408981466145204 ∧ GridScore 10000000 434220334639935732838391193782579654449762442496152115147965940029674236149760 20525172 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1915.1 s3_b17_l8_k272_1926.2 (by decide)
private theorem s3_b17_l8_k272_1928 : OddCensus 463168356949264781694283940034751631413079938662562256157830336031652518559744 4788413057365788737815964428582638749993608915081202614096792322964375240 ∧ GridScore 10000000 463168356949264781694283940034751631413079938662562256157830336031652518559744 20525179 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1915.1 s3_b17_l8_k272_1927.2 (by decide)
private theorem s3_b17_l8_k272_1929 : OddCensus 521064401567922879406069432539095585339714930995382538177559128035609083379712 5217151693079594007471953255892855010690929000649523357064755664709447372 ∧ GridScore 10000000 521064401567922879406069432539095585339714930995382538177559128035609083379712 20525192 :=
  checked_bundle (m:=253) (d:=159) (J:=3) (z:=5) s3_b17_l8_k272_1914.1 s3_b17_l8_k272_1928.2 (by decide)
private theorem s3_b17_l8_k272_1930 : OddCensus 578960446186580977117854925043439539266349923328202820197287920039565648199680 5934884334868497851685473931209523402745866649479486560630417999539044513 ∧ GridScore 10000000 578960446186580977117854925043439539266349923328202820197287920039565648199680 20525204 :=
  checked_bundle (m:=253) (d:=159) (J:=3) (z:=5) s3_b17_l8_k272_1915.1 s3_b17_l8_k272_1929.2 (by decide)
private theorem s3_b17_l8_k272_1931 : OddCensus 636856490805239074829640417547783493192984915661023102217016712043522213019648 6521071602615655978182549699975325909343803236355165097938564244249124611 ∧ GridScore 10000000 636856490805239074829640417547783493192984915661023102217016712043522213019648 20525215 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1919.1 s3_b17_l8_k272_1930.2 (by decide)
private theorem s3_b17_l8_k272_1932 : OddCensus 694752535423897172541425910052127447119619907993843384236745504047478777839616 6787417824358376495555783372906468563660369490595468819188648258640797950 ∧ GridScore 10000000 694752535423897172541425910052127447119619907993843384236745504047478777839616 20525224 :=
  checked_bundle (m:=255) (d:=160) (J:=3) (z:=5) s3_b17_l8_k272_1914.1 s3_b17_l8_k272_1931.2 (by decide)
private theorem s3_b17_l8_k272_1933 : OddCensus 752648580042555270253211402556471401046254900326663666256474296051435342659584 7679218744064576603692163141615325940483564645076185943882260185507370337 ∧ GridScore 10000000 752648580042555270253211402556471401046254900326663666256474296051435342659584 20525233 :=
  checked_bundle (m:=253) (d:=159) (J:=3) (z:=5) s3_b17_l8_k272_1918.1 s3_b17_l8_k272_1932.2 (by decide)
private theorem s3_b17_l8_k272_1934 : OddCensus 810544624661213367964996895060815354972889892659483948276203088055391907479552 8063508980989386632328839408813072477801439023771866640660974251007501888 ∧ GridScore 10000000 810544624661213367964996895060815354972889892659483948276203088055391907479552 20525241 :=
  checked_bundle (m:=254) (d:=160) (J:=3) (z:=5) s3_b17_l8_k272_1923.1 s3_b17_l8_k272_1933.2 (by decide)
private theorem s3_b17_l8_k272_1935 : OddCensus 868440669279871465676782387565159308899524884992304230295931880059348472299520 8500063047356189963836433229075214873961465253821127698739857973458646125 ∧ GridScore 10000000 868440669279871465676782387565159308899524884992304230295931880059348472299520 20525248 :=
  checked_bundle (m:=253) (d:=159) (J:=3) (z:=5) s3_b17_l8_k272_1920.1 s3_b17_l8_k272_1934.2 (by decide)
private theorem s3_b17_l8_k272_1936 : OddCensus 926336713898529563388567880069503262826159877325124512315660672063305037119488 9366800895792440570859419729982337040375467084035311216208942644149239063 ∧ GridScore 10000000 926336713898529563388567880069503262826159877325124512315660672063305037119488 20525255 :=
  checked_bundle (m:=251) (d:=158) (J:=3) (z:=5) s3_b17_l8_k272_1923.1 s3_b17_l8_k272_1935.2 (by decide)
private theorem s3_b17_l8_k272_1937 : OddCensus 1042128803135845758812138865078191170679429861990765076355118256071218166759424 9967583470055394560253953584134275692432713485848839607472694026205481992 ∧ GridScore 10000000 1042128803135845758812138865078191170679429861990765076355118256071218166759424 20525267 :=
  checked_bundle (m:=254) (d:=160) (J:=3) (z:=5) s3_b17_l8_k272_1926.1 s3_b17_l8_k272_1936.2 (by decide)
private theorem s3_b17_l8_k272_1938 : OddCensus 1157920892373161954235709850086879078532699846656405640394575840079131296399360 11465955689376644778899619759519157831261586381926620675167771910416954027 ∧ GridScore 10000000 1157920892373161954235709850086879078532699846656405640394575840079131296399360 20525279 :=
  checked_bundle (m:=254) (d:=160) (J:=3) (z:=5) s3_b17_l8_k272_1928.1 s3_b17_l8_k272_1937.2 (by decide)
private theorem s3_b17_l8_k272_1939 : OddCensus 1273712981610478149659280835095566986385969831322046204434033424087044426039296 12128118339539686887728024366991248130838629160425789865453873464507448719 ∧ GridScore 10000000 1273712981610478149659280835095566986385969831322046204434033424087044426039296 20525289 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1925.1 s3_b17_l8_k272_1938.2 (by decide)
private theorem s3_b17_l8_k272_1940 : OddCensus 1389505070847794345082851820104254894239239815987686768473491008094957555679232 12448193468570534701139723265876318639021622231568627641447197590009125768 ∧ GridScore 10000000 1389505070847794345082851820104254894239239815987686768473491008094957555679232 20525298 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1926.1 s3_b17_l8_k272_1939.2 (by decide)
private theorem s3_b17_l8_k272_1941 : OddCensus 1505297160085110540506422805112942802092509800653327332512948592102870685319168 14520296290311027047364459356699333650090409106852166924864534611978074382 ∧ GridScore 10000000 1505297160085110540506422805112942802092509800653327332512948592102870685319168 20525307 :=
  checked_bundle (m:=254) (d:=160) (J:=3) (z:=5) s3_b17_l8_k272_1930.1 s3_b17_l8_k272_1940.2 (by decide)
private theorem s3_b17_l8_k272_1942 : OddCensus 1621089249322426735929993790121630709945779785318967896552406176110783814959104 16031860678253236745122303856650892168962349114405971862822763402065223635 ∧ GridScore 10000000 1621089249322426735929993790121630709945779785318967896552406176110783814959104 20525315 :=
  checked_bundle (m:=254) (d:=160) (J:=3) (z:=5) s3_b17_l8_k272_1931.1 s3_b17_l8_k272_1941.2 (by decide)
private theorem s3_b17_l8_k272_1943 : OddCensus 1736881338559742931353564775130318617799049769984608460591863760118696944599040 16326764441516742268532433845672924394043194443231780335004333383573053360 ∧ GridScore 10000000 1736881338559742931353564775130318617799049769984608460591863760118696944599040 20525322 :=
  checked_bundle (m:=254) (d:=160) (J:=3) (z:=5) s3_b17_l8_k272_1932.1 s3_b17_l8_k272_1942.2 (by decide)
private theorem s3_b17_l8_k272_1944 : OddCensus 1852673427797059126777135760139006525652319754650249024631321344126610074238976 18172500022938778953966478661658427353904672092976128611279513822932851288 ∧ GridScore 10000000 1852673427797059126777135760139006525652319754650249024631321344126610074238976 20525329 :=
  checked_bundle (m:=254) (d:=160) (J:=3) (z:=5) s3_b17_l8_k272_1933.1 s3_b17_l8_k272_1943.2 (by decide)
private theorem s3_b17_l8_k272_1945 : OddCensus 2084257606271691517624277730156382341358859723981530152710236512142436333518848 19510724921579425559900819976132819474260828966935440459639796400926208380 ∧ GridScore 10000000 2084257606271691517624277730156382341358859723981530152710236512142436333518848 20525341 :=
  checked_bundle (m:=254) (d:=160) (J:=3) (z:=5) s3_b17_l8_k272_1934.1 s3_b17_l8_k272_1944.2 (by decide)
private theorem s3_b17_l8_k272_1946 : OddCensus 2315841784746323908471419700173758157065399693312811280789151680158262592798720 22693328618293367646989834075764485632147142943140642587419415851938240251 ∧ GridScore 10000000 2315841784746323908471419700173758157065399693312811280789151680158262592798720 20525352 :=
  checked_bundle (m:=254) (d:=160) (J:=3) (z:=5) s3_b17_l8_k272_1936.1 s3_b17_l8_k272_1945.2 (by decide)
private theorem s3_b17_l8_k272_1947 : OddCensus 2547425963220956299318561670191133972771939662644092408868066848174088852078592 24087654681684895813035683072419158830120772079679335830810089463033364381 ∧ GridScore 10000000 2547425963220956299318561670191133972771939662644092408868066848174088852078592 20525362 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1933.1 s3_b17_l8_k272_1946.2 (by decide)
private theorem s3_b17_l8_k272_1948 : OddCensus 2779010141695588690165703640208509788478479631975373536946982016189915111358464 24471944918609705841672359339616905367438646458375016527588803528533495932 ∧ GridScore 10000000 2779010141695588690165703640208509788478479631975373536946982016189915111358464 20525371 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1934.1 s3_b17_l8_k272_1947.2 (by decide)
private theorem s3_b17_l8_k272_1949 : OddCensus 3010594320170221081012845610225885604185019601306654665025897184205741370638336 28608222058740918164220694294407888755186392222086476652704519168178857379 ∧ GridScore 10000000 3010594320170221081012845610225885604185019601306654665025897184205741370638336 20525379 :=
  checked_bundle (m:=254) (d:=160) (J:=3) (z:=5) s3_b17_l8_k272_1938.1 s3_b17_l8_k272_1948.2 (by decide)
private theorem s3_b17_l8_k272_1950 : OddCensus 3242178498644853471859987580243261419891559570637935793104812352221567629918208 29877345817817839582538819643487128152421976377289248574868729241056731618 ∧ GridScore 10000000 3242178498644853471859987580243261419891559570637935793104812352221567629918208 20525387 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1936.1 s3_b17_l8_k272_1949.2 (by decide)
private theorem s3_b17_l8_k272_1951 : OddCensus 3473762677119485862707129550260637235598099539969216921183727520237393889198080 31526886702887266247093024211409230299787272136841250673078567839873636588 ∧ GridScore 10000000 3473762677119485862707129550260637235598099539969216921183727520237393889198080 20525394 :=
  checked_bundle (m:=254) (d:=160) (J:=3) (z:=5) s3_b17_l8_k272_1940.1 s3_b17_l8_k272_1950.2 (by decide)
private theorem s3_b17_l8_k272_1952 : OddCensus 3705346855594118253554271520278013051304639509300498049262642688253220148477952 35360131481814080835762946435845253930288487419474094514145847090430792452 ∧ GridScore 10000000 3705346855594118253554271520278013051304639509300498049262642688253220148477952 20525401 :=
  checked_bundle (m:=257) (d:=162) (J:=3) (z:=5) s3_b17_l8_k272_1942.1 s3_b17_l8_k272_1951.2 (by decide)
private theorem s3_b17_l8_k272_1953 : OddCensus 4168515212543383035248555460312764682717719447963060305420473024284872667037696 36740772245970165701743304263196997465294440312330514695845617380796439785 ∧ GridScore 10000000 4168515212543383035248555460312764682717719447963060305420473024284872667037696 20525413 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1939.1 s3_b17_l8_k272_1952.2 (by decide)
private theorem s3_b17_l8_k272_1954 : OddCensus 4631683569492647816942839400347516314130799386625622561578303360316525185597440 41162956359406093317490883144783026195886735242124139943570898825679615345 ∧ GridScore 10000000 4631683569492647816942839400347516314130799386625622561578303360316525185597440 20525423 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1940.1 s3_b17_l8_k272_1953.2 (by decide)
private theorem s3_b17_l8_k272_1955 : OddCensus 5094851926441912598637123340382267945543879325288184817736133696348177704157184 46705915508403343236653031392714044845653322179072798800960445033503889015 ∧ GridScore 10000000 5094851926441912598637123340382267945543879325288184817736133696348177704157184 20525433 :=
  checked_bundle (m:=258) (d:=162) (J:=3) (z:=5) s3_b17_l8_k272_1938.1 s3_b17_l8_k272_1954.2 (by decide)
private theorem s3_b17_l8_k272_1956 : OddCensus 5558020283391177380331407280417019576956959263950747073893964032379830222716928 47368078158566385345481436000186135145230364957571967991246546587594383707 ∧ GridScore 10000000 5558020283391177380331407280417019576956959263950747073893964032379830222716928 20525441 :=
  checked_bundle (m:=258) (d:=162) (J:=3) (z:=5) s3_b17_l8_k272_1939.1 s3_b17_l8_k272_1955.2 (by decide)
private theorem s3_b17_l8_k272_1957 : OddCensus 6021188640340442162025691220451771208370039202613309330051794368411482741276672 53245745301162460489555353689981548395726911171088867580591949258006539959 ∧ GridScore 10000000 6021188640340442162025691220451771208370039202613309330051794368411482741276672 20525449 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1943.1 s3_b17_l8_k272_1956.2 (by decide)
private theorem s3_b17_l8_k272_1958 : OddCensus 6484356997289706943719975160486522839783119141275871586209624704443135259836416 56685729591211112659406763638274174969648876966821887613127276342476110627 ∧ GridScore 10000000 6484356997289706943719975160486522839783119141275871586209624704443135259836416 20525456 :=
  checked_bundle (m:=257) (d:=162) (J:=3) (z:=5) s3_b17_l8_k272_1948.1 s3_b17_l8_k272_1957.2 (by decide)
private theorem s3_b17_l8_k272_1959 : OddCensus 6947525354238971725414259100521274471196199079938433842367455040474787778396160 60531814765630223583259619803142401698353847553443315176959369594741193490 ∧ GridScore 10000000 6947525354238971725414259100521274471196199079938433842367455040474787778396160 20525463 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1945.1 s3_b17_l8_k272_1958.2 (by decide)
private theorem s3_b17_l8_k272_1960 : OddCensus 7410693711188236507108543040556026102609279018600996098525285376506440296955904 67816527446749245472684513885475026078649463388299304776470946365134723872 ∧ GridScore 10000000 7410693711188236507108543040556026102609279018600996098525285376506440296955904 20525470 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1946.1 s3_b17_l8_k272_1959.2 (by decide)
private theorem s3_b17_l8_k272_1961 : OddCensus 8337030425086766070497110920625529365435438895926120610840946048569745334075392 73312962494545853441066242864830657499032394383488785491593577295611346513 ∧ GridScore 10000000 8337030425086766070497110920625529365435438895926120610840946048569745334075392 20525481 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1947.1 s3_b17_l8_k272_1960.2 (by decide)
private theorem s3_b17_l8_k272_1962 : OddCensus 9263367138985295633885678800695032628261598773251245123156606720633050371194880 81777819722933777650294049019160618916324165700118591046353370637951922663 ∧ GridScore 10000000 9263367138985295633885678800695032628261598773251245123156606720633050371194880 20525491 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1948.1 s3_b17_l8_k272_1961.2 (by decide)
private theorem s3_b17_l8_k272_1963 : OddCensus 10189703852883825197274246680764535891087758650576369635472267392696355408314368 86961972509034540771515745034399935761166582104958380365634328004030703450 ∧ GridScore 10000000 10189703852883825197274246680764535891087758650576369635472267392696355408314368 20525500 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1951.1 s3_b17_l8_k272_1962.2 (by decide)
private theorem s3_b17_l8_k272_1964 : OddCensus 11116040566782354760662814560834039153913918527901494147787928064759660445433856 90795217287961355360185667258835959391667797387591224206701607254587859314 ∧ GridScore 10000000 11116040566782354760662814560834039153913918527901494147787928064759660445433856 20525508 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1952.1 s3_b17_l8_k272_1963.2 (by decide)
private theorem s3_b17_l8_k272_1965 : OddCensus 12042377280680884324051382440903542416740078405226618660103588736822965482553344 105241197444831657265058233821756776738309998813187975078770964226818057363 ∧ GridScore 10000000 12042377280680884324051382440903542416740078405226618660103588736822965482553344 20525516 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1951.1 s3_b17_l8_k272_1964.2 (by decide)
private theorem s3_b17_l8_k272_1966 : OddCensus 12968713994579413887439950320973045679566238282551743172419249408886270519672832 111603195348653943612215126004623036070378276666442869645193625225150918456 ∧ GridScore 10000000 12968713994579413887439950320973045679566238282551743172419249408886270519672832 20525523 :=
  checked_bundle (m:=257) (d:=162) (J:=3) (z:=5) s3_b17_l8_k272_1956.1 s3_b17_l8_k272_1965.2 (by decide)
private theorem s3_b17_l8_k272_1967 : OddCensus 13895050708477943450828518201042548942392398159876867684734910080949575556792320 117673314646365274125024162287296087600147372187982609751668894885891769349 ∧ GridScore 10000000 13895050708477943450828518201042548942392398159876867684734910080949575556792320 20525530 :=
  checked_bundle (m:=257) (d:=162) (J:=3) (z:=5) s3_b17_l8_k272_1957.1 s3_b17_l8_k272_1966.2 (by decide)
private theorem s3_b17_l8_k272_1968 : OddCensus 14821387422376473014217086081112052205218558037201992197050570753012880593911808 127556055870934207658422453095320168094511384085405004001311916533149862956 ∧ GridScore 10000000 14821387422376473014217086081112052205218558037201992197050570753012880593911808 20525536 :=
  checked_bundle (m:=257) (d:=162) (J:=3) (z:=5) s3_b17_l8_k272_1958.1 s3_b17_l8_k272_1967.2 (by decide)
private theorem s3_b17_l8_k272_1969 : OddCensus 16674060850173532140994221841251058730870877791852241221681892097139490668150784 141080010938894176209023181335429914973463694810912628891523866459691597416 ∧ GridScore 10000000 16674060850173532140994221841251058730870877791852241221681892097139490668150784 20525547 :=
  checked_bundle (m:=258) (d:=162) (J:=3) (z:=5) s3_b17_l8_k272_1952.1 s3_b17_l8_k272_1968.2 (by decide)
private theorem s3_b17_l8_k272_1970 : OddCensus 18526734277970591267771357601390065256523197546502490246313213441266100742389760 158125020737503540008550195533112007150281515141143229728009394210894843504 ∧ GridScore 10000000 18526734277970591267771357601390065256523197546502490246313213441266100742389760 20525557 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1956.1 s3_b17_l8_k272_1969.2 (by decide)
private theorem s3_b17_l8_k272_1971 : OddCensus 20379407705767650394548493361529071782175517301152739270944534785392710816628736 171401986377924772632105061449123812621112467489677574562070889923055327214 ∧ GridScore 10000000 20379407705767650394548493361529071782175517301152739270944534785392710816628736 20525566 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1959.1 s3_b17_l8_k272_1970.2 (by decide)
private theorem s3_b17_l8_k272_1972 : OddCensus 22232081133564709521325629121668078307827837055802988295575856129519320890867712 177816016471300370487256547667280715752190409158155545818492576793829344482 ∧ GridScore 10000000 22232081133564709521325629121668078307827837055802988295575856129519320890867712 20525574 :=
  checked_bundle (m:=260) (d:=164) (J:=3) (z:=5) s3_b17_l8_k272_1964.1 s3_b17_l8_k272_1971.2 (by decide)
private theorem s3_b17_l8_k272_1973 : OddCensus 24084754561361768648102764881807084833480156810453237320207177473645930965106688 204105629219808016665015419197675939482679412606220876687577875773093641375 ∧ GridScore 10000000 24084754561361768648102764881807084833480156810453237320207177473645930965106688 20525582 :=
  checked_bundle (m:=256) (d:=161) (J:=3) (z:=5) s3_b17_l8_k272_1959.1 s3_b17_l8_k272_1972.2 (by decide)
private theorem s3_b17_l8_k272_1974 : OddCensus 25937427989158827774879900641946091359132476565103486344838498817772541039345664 211900677009914039752123044922307421152480669303781609722982977706004013668 ∧ GridScore 10000000 25937427989158827774879900641946091359132476565103486344838498817772541039345664 20525589 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1961.1 s3_b17_l8_k272_1973.2 (by decide)
private theorem s3_b17_l8_k272_1975 : OddCensus 27790101416955886901657036402085097884784796319753735369469820161899151113584640 229445544396295952778322411855955983467685590156819758209555314873441214899 ∧ GridScore 10000000 27790101416955886901657036402085097884784796319753735369469820161899151113584640 20525595 :=
  checked_bundle (m:=258) (d:=162) (J:=3) (z:=5) s3_b17_l8_k272_1957.1 s3_b17_l8_k272_1974.2 (by decide)
private theorem s3_b17_l8_k272_1976 : OddCensus 29642774844752946028434172162224104410437116074403984394101141506025761187823616 250505508595857954177050527620846053548803423851125867304986978519454253061 ∧ GridScore 10000000 29642774844752946028434172162224104410437116074403984394101141506025761187823616 20525601 :=
  checked_bundle (m:=258) (d:=162) (J:=3) (z:=5) s3_b17_l8_k272_1958.1 s3_b17_l8_k272_1975.2 (by decide)
private theorem s3_b17_l8_k272_1977 : OddCensus 33348121700347064281988443682502117461741755583704482443363784194278981336301568 257100474706403178933453829727808075775805727291942613284368887747059059900 ∧ GridScore 10000000 33348121700347064281988443682502117461741755583704482443363784194278981336301568 20525611 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1964.1 s3_b17_l8_k272_1976.2 (by decide)
private theorem s3_b17_l8_k272_1978 : OddCensus 37053468555941182535542715202780130513046395093004980492626426882532201484779520 299263997766347118100537756702224245853137583701597929002716124801367791380 ∧ GridScore 10000000 37053468555941182535542715202780130513046395093004980492626426882532201484779520 20525620 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1965.1 s3_b17_l8_k272_1977.2 (by decide)
private theorem s3_b17_l8_k272_1979 : OddCensus 40758815411535300789096986723058143564351034602305478541889069570785421633257472 325182765751575049080547841979933509777627025420461712746087938075654638588 ∧ GridScore 10000000 40758815411535300789096986723058143564351034602305478541889069570785421633257472 20525628 :=
  checked_bundle (m:=261) (d:=164) (J:=3) (z:=5) s3_b17_l8_k272_1963.1 s3_b17_l8_k272_1978.2 (by decide)
private theorem s3_b17_l8_k272_1980 : OddCensus 44464162267129419042651258243336156615655674111605976591151712259038641781735424 329016010530501863669217764204369533408128240703094556587155217326211794452 ∧ GridScore 10000000 44464162267129419042651258243336156615655674111605976591151712259038641781735424 20525635 :=
  checked_bundle (m:=261) (d:=164) (J:=3) (z:=5) s3_b17_l8_k272_1964.1 s3_b17_l8_k272_1979.2 (by decide)
private theorem s3_b17_l8_k272_1981 : OddCensus 48169509122723537296205529763614169666960313620906474640414354947291861930213376 390537897066556911568925425038888089549670589667439712508024787198398398295 ∧ GridScore 10000000 48169509122723537296205529763614169666960313620906474640414354947291861930213376 20525642 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1969.1 s3_b17_l8_k272_1980.2 (by decide)
private theorem s3_b17_l8_k272_1982 : OddCensus 51874855978317655549759801283892182718264953130206972689676997635545082078691328 417421812648832837872308559140754197350565656968666690465885243979713253238 ∧ GridScore 10000000 51874855978317655549759801283892182718264953130206972689676997635545082078691328 20525649 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1969.1 s3_b17_l8_k272_1981.2 (by decide)
private theorem s3_b17_l8_k272_1983 : OddCensus 55580202833911773803314072804170195769569592639507470738939640323798302227169280 435300449768239912630663799648065534457178064981728878190788195031680177814 ∧ GridScore 10000000 55580202833911773803314072804170195769569592639507470738939640323798302227169280 20525655 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1970.1 s3_b17_l8_k272_1982.2 (by decide)
private theorem s3_b17_l8_k272_1984 : OddCensus 59285549689505892056868344324448208820874232148807968788202283012051522375647232 476294958311734782516430025975572692658698672314321787871127570825919194955 ∧ GridScore 10000000 59285549689505892056868344324448208820874232148807968788202283012051522375647232 20525661 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1971.1 s3_b17_l8_k272_1983.2 (by decide)
private theorem s3_b17_l8_k272_1985 : OddCensus 66696243400694128563976887365004234923483511167408964886727568388557962672603136 510426531308184017633792872605224948520466268966858323973827137778771745654 ∧ GridScore 10000000 66696243400694128563976887365004234923483511167408964886727568388557962672603136 20525671 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1972.1 s3_b17_l8_k272_1984.2 (by decide)
private theorem s3_b17_l8_k272_1986 : OddCensus 74106937111882365071085430405560261026092790186009960985252853765064402969559040 591317602542041227377146238648981632782539994700209197647050773621429430921 ∧ GridScore 10000000 74106937111882365071085430405560261026092790186009960985252853765064402969559040 20525680 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1973.1 s3_b17_l8_k272_1985.2 (by decide)
private theorem s3_b17_l8_k272_1987 : OddCensus 81517630823070601578193973446116287128702069204610957083778139141570843266514944 625044243534583324068649741419572122865570121714444174509270473306013735587 ∧ GridScore 10000000 81517630823070601578193973446116287128702069204610957083778139141570843266514944 20525688 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_1976.1 s3_b17_l8_k272_1986.2 (by decide)
private theorem s3_b17_l8_k272_1988 : OddCensus 88928324534258838085302516486672313231311348223211953182303424518077283563470848 631639209645128548825053043526534145092572425155260920488652382533618542426 ∧ GridScore 10000000 88928324534258838085302516486672313231311348223211953182303424518077283563470848 20525695 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_1977.1 s3_b17_l8_k272_1987.2 (by decide)
private theorem s3_b17_l8_k272_1989 : OddCensus 96339018245447074592411059527228339333920627241812949280828709894583723860426752 755182619640930938694430090825095179998424929322165193628953305923708983170 ∧ GridScore 10000000 96339018245447074592411059527228339333920627241812949280828709894583723860426752 20525702 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1977.1 s3_b17_l8_k272_1988.2 (by decide)
private theorem s3_b17_l8_k272_1990 : OddCensus 103749711956635311099519602567784365436529906260413945379353995271090164157382656 783733789864802286915469677546219777658909171989055345363648609306551195089 ∧ GridScore 10000000 103749711956635311099519602567784365436529906260413945379353995271090164157382656 20525708 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1977.1 s3_b17_l8_k272_1989.2 (by decide)
private theorem s3_b17_l8_k272_1991 : OddCensus 111160405667823547606628145608340391539139185279014941477879280647596604454338560 853614855827819863344764964932131300466930683382769225928273726442938460000 ∧ GridScore 10000000 111160405667823547606628145608340391539139185279014941477879280647596604454338560 20525714 :=
  checked_bundle (m:=259) (d:=163) (J:=3) (z:=5) s3_b17_l8_k272_1978.1 s3_b17_l8_k272_1990.2 (by decide)
private theorem s3_b17_l8_k272_1992 : OddCensus 118571099379011784113736688648896417641748464297615937576404566024103044751294464 890824112938589918506616584902458637383278287498072017393580459506051018241 ∧ GridScore 10000000 118571099379011784113736688648896417641748464297615937576404566024103044751294464 20525720 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_1980.1 s3_b17_l8_k272_1991.2 (by decide)
private theorem s3_b17_l8_k272_1993 : OddCensus 133392486801388257127953774730008469846967022334817929773455136777115925345206272 971762854434024703860550120564408797825187057238452610425729717961930865314 ∧ GridScore 10000000 133392486801388257127953774730008469846967022334817929773455136777115925345206272 20525730 :=
  checked_bundle (m:=261) (d:=164) (J:=3) (z:=5) s3_b17_l8_k272_1977.1 s3_b17_l8_k272_1992.2 (by decide)
private theorem s3_b17_l8_k272_1994 : OddCensus 148213874223764730142170860811120522052185580372019921970505707530128805939118080 1133036774115238897182150096011591754910749135305859592334303760052051564363 ∧ GridScore 10000000 148213874223764730142170860811120522052185580372019921970505707530128805939118080 20525739 :=
  checked_bundle (m:=261) (d:=164) (J:=3) (z:=5) s3_b17_l8_k272_1978.1 s3_b17_l8_k272_1993.2 (by decide)
private theorem s3_b17_l8_k272_1995 : OddCensus 163035261646141203156387946892232574257404138409221914167556278283141686533029888 1219282678494206323632367072554535645638301434748424517570235016629943967160 ∧ GridScore 10000000 163035261646141203156387946892232574257404138409221914167556278283141686533029888 20525747 :=
  checked_bundle (m:=263) (d:=166) (J:=3) (z:=5) s3_b17_l8_k272_1988.1 s3_b17_l8_k272_1994.2 (by decide)
private theorem s3_b17_l8_k272_1996 : OddCensus 177856649068517676170605032973344626462622696446423906364606849036154567126941696 1259504001185634757416991300202677087153999664693494938382394127351890710706 ∧ GridScore 10000000 177856649068517676170605032973344626462622696446423906364606849036154567126941696 20525754 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_1985.1 s3_b17_l8_k272_1995.2 (by decide)
private theorem s3_b17_l8_k272_1997 : OddCensus 192678036490894149184822119054456678667841254483625898561657419789167447720853504 1462531466657989198959569861293789172623742584587204708220066032520706106416 ∧ GridScore 10000000 192678036490894149184822119054456678667841254483625898561657419789167447720853504 20525761 :=
  checked_bundle (m:=261) (d:=164) (J:=3) (z:=5) s3_b17_l8_k272_1981.1 s3_b17_l8_k272_1996.2 (by decide)
private theorem s3_b17_l8_k272_1998 : OddCensus 207499423913270622199039205135568730873059812520827890758707990542180328314765312 1561391080881396748797647775916387296157486866372739942519979210272412441902 ∧ GridScore 10000000 207499423913270622199039205135568730873059812520827890758707990542180328314765312 20525767 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_1987.1 s3_b17_l8_k272_1997.2 (by decide)
private theorem s3_b17_l8_k272_1999 : OddCensus 222320811335647095213256291216680783078278370558029882955758561295193208908677120 1626404415980942454175824284375733404539480281559245540093056245389799853504 ∧ GridScore 10000000 222320811335647095213256291216680783078278370558029882955758561295193208908677120 20525773 :=
  checked_bundle (m:=261) (d:=164) (J:=3) (z:=5) s3_b17_l8_k272_1983.1 s3_b17_l8_k272_1998.2 (by decide)
private theorem s3_b17_l8_k272_2000 : OddCensus 237142198758023568227473377297792835283496928595231875152809132048206089502588928 1749635482388664583272204200135113950391089258213785884295578347349255086697 ∧ GridScore 10000000 237142198758023568227473377297792835283496928595231875152809132048206089502588928 20525778 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_1988.1 s3_b17_l8_k272_1999.2 (by decide)
private theorem s3_b17_l8_k272_2001 : OddCensus 266784973602776514255907549460016939693934044669635859546910273554231850690412544 1878798824457107048369227732221273387948725022912120115241803790283387430748 ∧ GridScore 10000000 266784973602776514255907549460016939693934044669635859546910273554231850690412544 20525787 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_1989.1 s3_b17_l8_k272_2000.2 (by decide)
private theorem s3_b17_l8_k272_2002 : OddCensus 296427748447529460284341721622241044104371160744039843941011415060257611878236160 2164500428113358657965362213227672543075614125904383301143265958195896648841 ∧ GridScore 10000000 296427748447529460284341721622241044104371160744039843941011415060257611878236160 20525796 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_1991.1 s3_b17_l8_k272_2001.2 (by decide)
private theorem s3_b17_l8_k272_2003 : OddCensus 326070523292282406312775893784465148514808276818443828335112556566283373066059776 2241857265522809037116369225414208559712136634595077027906179353454031363814 ∧ GridScore 10000000 326070523292282406312775893784465148514808276818443828335112556566283373066059776 20525803 :=
  checked_bundle (m:=264) (d:=166) (J:=3) (z:=5) s3_b17_l8_k272_1988.1 s3_b17_l8_k272_2002.2 (by decide)
private theorem s3_b17_l8_k272_2004 : OddCensus 355713298137035352341210065946689252925245392892847812729213698072309134253883392 2365400675518611426985746272712769594617989138761981301046480276844121804558 ∧ GridScore 10000000 355713298137035352341210065946689252925245392892847812729213698072309134253883392 20525810 :=
  checked_bundle (m:=264) (d:=166) (J:=3) (z:=5) s3_b17_l8_k272_1989.1 s3_b17_l8_k272_2003.2 (by decide)
private theorem s3_b17_l8_k272_2005 : OddCensus 385356072981788298369644238108913357335682508967251797123314839578334895441707008 2818461081339503061694346558105859066836199275690791974753579486591569235730 ∧ GridScore 10000000 385356072981788298369644238108913357335682508967251797123314839578334895441707008 20525817 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_1994.1 s3_b17_l8_k272_2004.2 (by decide)
private theorem s3_b17_l8_k272_2006 : OddCensus 414998847826541244398078410271137461746119625041655781517415981084360656629530624 3046831325668937115851274598528788730815283383486337002977957904986978578900 ∧ GridScore 10000000 414998847826541244398078410271137461746119625041655781517415981084360656629530624 20525823 :=
  checked_bundle (m:=261) (d:=164) (J:=3) (z:=5) s3_b17_l8_k272_1990.1 s3_b17_l8_k272_2005.2 (by decide)
private theorem s3_b17_l8_k272_2007 : OddCensus 444641622671294190426512582433361566156556741116059765911517122590386417817354240 3091976353187833173090363141548165992222134924065016053591652490562741379790 ∧ GridScore 10000000 444641622671294190426512582433361566156556741116059765911517122590386417817354240 20525828 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_1995.1 s3_b17_l8_k272_2006.2 (by decide)
private theorem s3_b17_l8_k272_2008 : OddCensus 474284397516047136454946754595585670566993857190463750305618264096412179005177856 3319467043348624291820786976095670468396216502941745628005953348677967864599 ∧ GridScore 10000000 474284397516047136454946754595585670566993857190463750305618264096412179005177856 20525833 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_1996.1 s3_b17_l8_k272_2007.2 (by decide)
private theorem s3_b17_l8_k272_2009 : OddCensus 533569947205553028511815098920033879387868089339271719093820547108463701380825088 3709763876290341418309165144086145588524342771767114551445767001240063001572 ∧ GridScore 10000000 533569947205553028511815098920033879387868089339271719093820547108463701380825088 20525842 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_1997.1 s3_b17_l8_k272_2008.2 (by decide)
private theorem s3_b17_l8_k272_2010 : OddCensus 592855496895058920568683443244482088208742321488079687882022830120515223756472320 4242555628479379968189372296179217487105063906071043732717116189351674327879 ∧ GridScore 10000000 592855496895058920568683443244482088208742321488079687882022830120515223756472320 20525850 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_1999.1 s3_b17_l8_k272_2009.2 (by decide)
private theorem s3_b17_l8_k272_2011 : OddCensus 652141046584564812625551787568930297029616553636887656670225113132566746132119552 4409114194771598444784104597241135411677263394410278784374096836884531961532 ∧ GridScore 10000000 652141046584564812625551787568930297029616553636887656670225113132566746132119552 20525857 :=
  checked_bundle (m:=265) (d:=167) (J:=3) (z:=5) s3_b17_l8_k272_2001.1 s3_b17_l8_k272_2010.2 (by decide)
private theorem s3_b17_l8_k272_2012 : OddCensus 711426596274070704682420131893378505850490785785695625458427396144618268507766784 4682967578413350175542202225069138001862871003466836923055119974361531749192 ∧ GridScore 10000000 711426596274070704682420131893378505850490785785695625458427396144618268507766784 20525863 :=
  checked_bundle (m:=264) (d:=166) (J:=3) (z:=5) s3_b17_l8_k272_1997.1 s3_b17_l8_k272_2011.2 (by decide)
private theorem s3_b17_l8_k272_2013 : OddCensus 770712145963576596739288476217826714671365017934503594246629679156669790883414016 5529729110489246911762108652628608764274731146142818108175892891730890088268 ∧ GridScore 10000000 770712145963576596739288476217826714671365017934503594246629679156669790883414016 20525869 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_2002.1 s3_b17_l8_k272_2012.2 (by decide)
private theorem s3_b17_l8_k272_2014 : OddCensus 829997695653082488796156820542274923492239250083311563034831962168721313259061248 5775180622082865804000494654854299986939999781813326152839395774650287140167 ∧ GridScore 10000000 829997695653082488796156820542274923492239250083311563034831962168721313259061248 20525875 :=
  checked_bundle (m:=264) (d:=166) (J:=3) (z:=5) s3_b17_l8_k272_2000.1 s3_b17_l8_k272_2013.2 (by decide)
private theorem s3_b17_l8_k272_2015 : OddCensus 889283245342588380853025164866723132313113482232119531823034245180772835634708480 5987244614910062736032361363401469252879803613228260099949014301319626189074 ∧ GridScore 10000000 889283245342588380853025164866723132313113482232119531823034245180772835634708480 20525880 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_2003.1 s3_b17_l8_k272_2014.2 (by decide)
private theorem s3_b17_l8_k272_2016 : OddCensus 948568795032094272909893509191171341133987714380927500611236528192824358010355712 6479706827771950420565691139711157954450639554727052722487674199952234209037 ∧ GridScore 10000000 948568795032094272909893509191171341133987714380927500611236528192824358010355712 20525885 :=
  checked_bundle (m:=262) (d:=165) (J:=3) (z:=5) s3_b17_l8_k272_2004.1 s3_b17_l8_k272_2015.2 (by decide)
private theorem s3_b17_l8_k272_2017 : OddCensus 1067139894411106057023630197840067758775736178678543438187641094216927402761650176 6995154595746400122839310758890695786934306754223831623395846870957135113005 ∧ GridScore 10000000 1067139894411106057023630197840067758775736178678543438187641094216927402761650176 20525894 :=
  checked_bundle (m:=264) (d:=166) (J:=3) (z:=5) s3_b17_l8_k272_2002.1 s3_b17_l8_k272_2016.2 (by decide)
private theorem s3_b17_l8_k272_2018 : OddCensus 1185710993790117841137366886488964176417484642976159375764045660241030447512944640 7877620461094690746135975862021069010880611367634433403867523751675476238672 ∧ GridScore 10000000 1185710993790117841137366886488964176417484642976159375764045660241030447512944640 20525902 :=
  checked_bundle (m:=264) (d:=166) (J:=3) (z:=5) s3_b17_l8_k272_2003.1 s3_b17_l8_k272_2017.2 (by decide)
private theorem s3_b17_l8_k272_2019 : OddCensus 1304282093169129625251103575137860594059233107273775313340450226265133492264239104 8770394616919324211138918874125869635981419514763431889710353094442352063140 ∧ GridScore 10000000 1304282093169129625251103575137860594059233107273775313340450226265133492264239104 20525909 :=
  checked_bundle (m:=265) (d:=167) (J:=3) (z:=5) s3_b17_l8_k272_2009.1 s3_b17_l8_k272_2018.2 (by decide)
private theorem s3_b17_l8_k272_2020 : OddCensus 1422853192548141409364840263786757011700981571571391250916854792289236537015533568 9079597200916597269850182373938417101234702832853833690585626253996616181331 ∧ GridScore 10000000 1422853192548141409364840263786757011700981571571391250916854792289236537015533568 20525915 :=
  checked_bundle (m:=266) (d:=167) (J:=3) (z:=5) s3_b17_l8_k272_2002.1 s3_b17_l8_k272_2019.2 (by decide)
private theorem s3_b17_l8_k272_2021 : OddCensus 1541424291927153193478576952435653429342730035869007188493259358313339581766828032 10292812577118499313162197417023323596603322325965509486356829274128836275146 ∧ GridScore 10000000 1541424291927153193478576952435653429342730035869007188493259358313339581766828032 20525921 :=
  checked_bundle (m:=264) (d:=166) (J:=3) (z:=5) s3_b17_l8_k272_2006.1 s3_b17_l8_k272_2020.2 (by decide)
private theorem s3_b17_l8_k272_2022 : OddCensus 1659995391306164977592313641084549846984478500166623126069663924337442626518122496 11008756004199578666579394387618793061184216932212233595885852590864393076152 ∧ GridScore 10000000 1659995391306164977592313641084549846984478500166623126069663924337442626518122496 20525927 :=
  checked_bundle (m:=265) (d:=167) (J:=3) (z:=5) s3_b17_l8_k272_2012.1 s3_b17_l8_k272_2021.2 (by decide)
private theorem s3_b17_l8_k272_2023 : OddCensus 1778566490685176761706050329733446264626226964464239063646068490361545671269416960 11760854155678743859765746053524517661622163818966195088533401855842127108512 ∧ GridScore 10000000 1778566490685176761706050329733446264626226964464239063646068490361545671269416960 20525932 :=
  checked_bundle (m:=264) (d:=166) (J:=3) (z:=5) s3_b17_l8_k272_2009.1 s3_b17_l8_k272_2022.2 (by decide)
private theorem s3_b17_l8_k272_2024 : OddCensus 1897137590064188545819787018382342682267975428761855001222473056385648716020711424 12565963183617584103911404144468354868931945923686103142242165341302333519206 ∧ GridScore 10000000 1897137590064188545819787018382342682267975428761855001222473056385648716020711424 20525937 :=
  checked_bundle (m:=264) (d:=166) (J:=3) (z:=5) s3_b17_l8_k272_2009.1 s3_b17_l8_k272_2023.2 (by decide)
private theorem s3_b17_l8_k272_2025 : OddCensus 2134279788822212114047260395680135517551472357357086876375282188433854805523300352 13578190725853536925276991958461055324065418727722736107345893441123059781426 ∧ GridScore 10000000 2134279788822212114047260395680135517551472357357086876375282188433854805523300352 20525945 :=
  checked_bundle (m:=265) (d:=167) (J:=3) (z:=5) s3_b17_l8_k272_2015.1 s3_b17_l8_k272_2024.2 (by decide)
private theorem s3_b17_l8_k272_2026 : OddCensus 2371421987580235682274733772977928352834969285952318751528091320482060895025889280 15656318086486491160819712271985459837979938778835432290363874227096515168731 ∧ GridScore 10000000 2371421987580235682274733772977928352834969285952318751528091320482060895025889280 20525953 :=
  checked_bundle (m:=264) (d:=166) (J:=3) (z:=5) s3_b17_l8_k272_2011.1 s3_b17_l8_k272_2025.2 (by decide)
private theorem s3_b17_l8_k272_2027 : OddCensus 2608564186338259250502207150275721188118466214547550626680900452530266984528478208 16658265128344814154876135904225291899359324795701823648524590828188156882465 ∧ GridScore 10000000 2608564186338259250502207150275721188118466214547550626680900452530266984528478208 20525960 :=
  checked_bundle (m:=267) (d:=168) (J:=3) (z:=5) s3_b17_l8_k272_2014.1 s3_b17_l8_k272_2026.2 (by decide)
private theorem s3_b17_l8_k272_2028 : OddCensus 2845706385096282818729680527573514023401963143142782501833709584578473074031067136 16870329121172011086908002612772461165299128627116757595634209354857495931372 ∧ GridScore 10000000 2845706385096282818729680527573514023401963143142782501833709584578473074031067136 20525966 :=
  checked_bundle (m:=267) (d:=168) (J:=3) (z:=5) s3_b17_l8_k272_2015.1 s3_b17_l8_k272_2027.2 (by decide)
private theorem s3_b17_l8_k272_2029 : OddCensus 3082848583854306386957153904871306858685460071738014376986518716626679163533656064 20156813783334535495005864766715248742759842186505145900805671804147502451668 ∧ GridScore 10000000 3082848583854306386957153904871306858685460071738014376986518716626679163533656064 20525972 :=
  checked_bundle (m:=265) (d:=167) (J:=3) (z:=5) s3_b17_l8_k272_2019.1 s3_b17_l8_k272_2028.2 (by decide)
private theorem s3_b17_l8_k272_2030 : OddCensus 3319990782612329955184627282169099693968957000333246252139327848674885253036244992 21693288316355756090142266160403996725221479155208354027118592574822195997709 ∧ GridScore 10000000 3319990782612329955184627282169099693968957000333246252139327848674885253036244992 20525978 :=
  checked_bundle (m:=265) (d:=167) (J:=3) (z:=5) s3_b17_l8_k272_2020.1 s3_b17_l8_k272_2029.2 (by decide)
private theorem s3_b17_l8_k272_2031 : OddCensus 3557132981370353523412100659466892529252453928928478127292136980723091342538833920 22944389428690956295236581742122633715246014183456302832018294507134558929066 ∧ GridScore 10000000 3557132981370353523412100659466892529252453928928478127292136980723091342538833920 20525983 :=
  checked_bundle (m:=265) (d:=167) (J:=3) (z:=5) s3_b17_l8_k272_2021.1 s3_b17_l8_k272_2030.2 (by decide)
private theorem s3_b17_l8_k272_2032 : OddCensus 3794275180128377091639574036764685364535950857523710002444946112771297432041422848 24202247220487613272449437736077556879509598888467179647395316331982280852119 ∧ GridScore 10000000 3794275180128377091639574036764685364535950857523710002444946112771297432041422848 20525988 :=
  checked_bundle (m:=267) (d:=168) (J:=3) (z:=5) s3_b17_l8_k272_2018.1 s3_b17_l8_k272_2031.2 (by decide)
private theorem s3_b17_l8_k272_2033 : OddCensus 4268559577644424228094520791360271035102944714714173752750564376867709611046600704 26732534933319778571686821845533702927357069734076611268276095188721784786544 ∧ GridScore 10000000 4268559577644424228094520791360271035102944714714173752750564376867709611046600704 20525996 :=
  checked_bundle (m:=266) (d:=167) (J:=3) (z:=5) s3_b17_l8_k272_2015.1 s3_b17_l8_k272_2032.2 (by decide)
private theorem s3_b17_l8_k272_2034 : OddCensus 4742843975160471364549467545955856705669938571904637503056182640964121790051778560 30508338371268010803071687329609474233345536342200949339846967201867925151878 ∧ GridScore 10000000 4742843975160471364549467545955856705669938571904637503056182640964121790051778560 20526004 :=
  checked_bundle (m:=264) (d:=166) (J:=3) (z:=5) s3_b17_l8_k272_2019.1 s3_b17_l8_k272_2033.2 (by decide)
private theorem s3_b17_l8_k272_2035 : OddCensus 5217128372676518501004414300551442376236932429095101253361800905060533969056956416 32555556003212222398388568446110020502029456513958926125838091290631643762306 ∧ GridScore 10000000 5217128372676518501004414300551442376236932429095101253361800905060533969056956416 20526011 :=
  checked_bundle (m:=265) (d:=167) (J:=3) (z:=5) s3_b17_l8_k272_2025.1 s3_b17_l8_k272_2034.2 (by decide)
private theorem s3_b17_l8_k272_2036 : OddCensus 5691412770192565637459361055147028046803926286285565003667419169156946148062134272 33527023168202640561517028552266501486460813846743190079903791962917866593108 ∧ GridScore 10000000 5691412770192565637459361055147028046803926286285565003667419169156946148062134272 20526017 :=
  checked_bundle (m:=267) (d:=168) (J:=3) (z:=5) s3_b17_l8_k272_2023.1 s3_b17_l8_k272_2035.2 (by decide)
private theorem s3_b17_l8_k272_2037 : OddCensus 6165697167708612773914307809742613717370920143476028753973037433253358327067312128 39187571982058987211677427570653095317026590597409015475692574581971617450442 ∧ GridScore 10000000 6165697167708612773914307809742613717370920143476028753973037433253358327067312128 20526023 :=
  checked_bundle (m:=264) (d:=166) (J:=3) (z:=5) s3_b17_l8_k272_2022.1 s3_b17_l8_k272_2036.2 (by decide)
private theorem s3_b17_l8_k272_2038 : OddCensus 6639981565224659910369254564338199387937914000666492504278655697349770506072489984 40785901991508407802466095081888535105113731262443979846558881074967734137171 ∧ GridScore 10000000 6639981565224659910369254564338199387937914000666492504278655697349770506072489984 20526028 :=
  checked_bundle (m:=267) (d:=168) (J:=3) (z:=5) s3_b17_l8_k272_2025.1 s3_b17_l8_k272_2037.2 (by decide)
private theorem s3_b17_l8_k272_2039 : OddCensus 7114265962740707046824201318933785058504907857856956254584273961446182685077667840 44868296441134692372586298220577046387398765860712761433568630753132433937596 ∧ GridScore 10000000 7114265962740707046824201318933785058504907857856956254584273961446182685077667840 20526033 :=
  checked_bundle (m:=266) (d:=167) (J:=3) (z:=5) s3_b17_l8_k272_2021.1 s3_b17_l8_k272_2038.2 (by decide)
private theorem s3_b17_l8_k272_2040 : OddCensus 7588550360256754183279148073529370729071901715047420004889892225542594864082845696 47952397120660642693787209743300000509117848737848618252132396404579949452750 ∧ GridScore 10000000 7588550360256754183279148073529370729071901715047420004889892225542594864082845696 20526038 :=
  checked_bundle (m:=265) (d:=167) (J:=3) (z:=5) s3_b17_l8_k272_2029.1 s3_b17_l8_k272_2039.2 (by decide)
theorem verified_grid_s3_b17_l8_k272_ : OddCensus 7588550360256754183279148073529370729071901715047420004889892225542594864082845696 47952397120660642693787209743300000509117848737848618252132396404579949452750 ∧ GridScore 10000000 7588550360256754183279148073529370729071901715047420004889892225542594864082845696 20526038 := s3_b17_l8_k272_2040
end CollatzLib.CycleShape
