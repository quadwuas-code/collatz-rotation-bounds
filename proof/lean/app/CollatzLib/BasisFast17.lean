import CollatzLib.OctetJoin
namespace CollatzLib.CycleShape
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
private theorem basis_17_2 : octetBasin 131072 100 18 0 2 0 1=true := by decide
private theorem basis_17_4 : octetBasin 131072 100 17 1 4 1 3=true := by decide
private theorem basis_17_7 : octetBasin 131072 100 15 3 16 2 9=true := by decide
private theorem basis_17_9 : octetBasin 131072 100 14 11 32 10 27=true := by decide
private theorem basis_17_19 : octetBasin 131072 100 5 27 16384 103 59049=true := by decide
private theorem basis_17_23 : octetBasin 131072 100 2 8219 131072 99994 1594323=true := by decide
private theorem basis_17_24 : octetBasin 131072 100 2 73755 131072 2691467 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=2554793) (by decide)
  apply octet_step (z:=21825530) (by decide)
  apply octet_step (z:=20717207) (by decide)
  apply octet_step (z:=2185018) (by decide)
  apply octet_step (z:=691355) (by decide)
  apply octet_step (z:=1968745) (by decide)
  apply octet_step (z:=1868771) (by decide)
  apply octet_step (z:=65699) (by decide)
  exact octet_done (by decide)
private theorem basis_17_22 : octetBasin 131072 100 3 8219 65536 199988 1594323=true := octet_join (by decide) basis_17_23 basis_17_24
private theorem basis_17_25 : octetBasin 131072 100 3 40987 65536 332383 531441=true := by decide
private theorem basis_17_21 : octetBasin 131072 100 4 8219 32768 133325 531441=true := octet_join (by decide) basis_17_22 basis_17_25
private theorem basis_17_26 : octetBasin 131072 100 4 24603 32768 133015 177147=true := by decide
private theorem basis_17_20 : octetBasin 131072 100 5 8219 16384 88883 177147=true := octet_join (by decide) basis_17_21 basis_17_26
private theorem basis_17_18 : octetBasin 131072 100 6 27 8192 206 59049=true := octet_join (by decide) basis_17_19 basis_17_20
private theorem basis_17_27 : octetBasin 131072 100 6 4123 8192 9910 19683=true := by decide
private theorem basis_17_17 : octetBasin 131072 100 7 27 4096 137 19683=true := octet_join (by decide) basis_17_18 basis_17_27
private theorem basis_17_28 : octetBasin 131072 100 7 2075 4096 3326 6561=true := by decide
private theorem basis_17_16 : octetBasin 131072 100 8 27 2048 91 6561=true := octet_join (by decide) basis_17_17 basis_17_28
private theorem basis_17_32 : octetBasin 131072 100 5 1051 16384 11380 177147=true := by decide
private theorem basis_17_35 : octetBasin 131072 100 3 9243 65536 224896 1594323=true := by decide
private theorem basis_17_37 : octetBasin 131072 100 2 42011 131072 4599260 14348907=true := by decide
private theorem basis_17_38 : octetBasin 131072 100 2 107547 131072 3924571 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=11175833) (by decide)
  apply octet_step (z:=3536104) (by decide)
  apply octet_step (z:=372950) (by decide)
  apply octet_step (z:=354014) (by decide)
  apply octet_step (z:=1008116) (by decide)
  apply octet_step (z:=318977) (by decide)
  apply octet_step (z:=100927) (by decide)
  exact octet_done (by decide)
private theorem basis_17_36 : octetBasin 131072 100 3 42011 65536 3066173 4782969=true := octet_join (by decide) basis_17_37 basis_17_38
private theorem basis_17_34 : octetBasin 131072 100 4 9243 32768 449792 1594323=true := octet_join (by decide) basis_17_35 basis_17_36
private theorem basis_17_39 : octetBasin 131072 100 4 25627 32768 415651 531441=true := by decide
private theorem basis_17_33 : octetBasin 131072 100 5 9243 16384 299861 531441=true := octet_join (by decide) basis_17_34 basis_17_39
private theorem basis_17_31 : octetBasin 131072 100 6 1051 8192 22760 177147=true := octet_join (by decide) basis_17_32 basis_17_33
private theorem basis_17_40 : octetBasin 131072 100 6 5147 8192 37111 59049=true := by decide
private theorem basis_17_30 : octetBasin 131072 100 7 1051 4096 15173 59049=true := octet_join (by decide) basis_17_31 basis_17_40
private theorem basis_17_43 : octetBasin 131072 100 5 3099 16384 33524 177147=true := by decide
private theorem basis_17_47 : octetBasin 131072 100 2 11291 131072 45787 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=43463) (by decide)
  apply octet_step (z:=41257) (by decide)
  apply octet_step (z:=117490) (by decide)
  apply octet_step (z:=111527) (by decide)
  apply octet_step (z:=317594) (by decide)
  apply octet_step (z:=33497) (by decide)
  apply octet_step (z:=3533) (by decide)
  exact octet_done (by decide)
private theorem basis_17_48 : octetBasin 131072 100 2 76827 131072 934523 1594323=true := by decide
private theorem basis_17_46 : octetBasin 131072 100 3 11291 65536 91574 531441=true := octet_join (by decide) basis_17_47 basis_17_48
private theorem basis_17_49 : octetBasin 131072 100 3 44059 65536 119098 177147=true := by decide
private theorem basis_17_45 : octetBasin 131072 100 4 11291 32768 61049 177147=true := octet_join (by decide) basis_17_46 basis_17_49
private theorem basis_17_50 : octetBasin 131072 100 4 27675 32768 49874 59049=true := by decide
private theorem basis_17_44 : octetBasin 131072 100 5 11291 16384 40699 59049=true := octet_join (by decide) basis_17_45 basis_17_50
private theorem basis_17_42 : octetBasin 131072 100 6 3099 8192 22349 59049=true := octet_join (by decide) basis_17_43 basis_17_44
private theorem basis_17_51 : octetBasin 131072 100 6 7195 8192 17291 19683=true := by decide
private theorem basis_17_41 : octetBasin 131072 100 7 3099 4096 14899 19683=true := octet_join (by decide) basis_17_42 basis_17_51
private theorem basis_17_29 : octetBasin 131072 100 8 1051 2048 10115 19683=true := octet_join (by decide) basis_17_30 basis_17_41
private theorem basis_17_15 : octetBasin 131072 100 9 27 1024 182 6561=true := octet_join (by decide) basis_17_16 basis_17_29
private theorem basis_17_53 : octetBasin 131072 100 8 539 2048 577 2187=true := by decide
private theorem basis_17_56 : octetBasin 131072 100 6 1563 8192 1253 6561=true := by decide
private theorem basis_17_59 : octetBasin 131072 100 4 5659 32768 10201 59049=true := by decide
private theorem basis_17_62 : octetBasin 131072 100 2 22043 131072 89383 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=84845) (by decide)
  apply octet_step (z:=80540) (by decide)
  apply octet_step (z:=76454) (by decide)
  apply octet_step (z:=72575) (by decide)
  apply octet_step (z:=620014) (by decide)
  apply octet_step (z:=196177) (by decide)
  apply octet_step (z:=186218) (by decide)
  apply octet_step (z:=6547) (by decide)
  exact octet_done (by decide)
private theorem basis_17_63 : octetBasin 131072 100 2 87579 131072 1065311 1594323=true := by decide
private theorem basis_17_61 : octetBasin 131072 100 3 22043 65536 178766 531441=true := octet_join (by decide) basis_17_62 basis_17_63
private theorem basis_17_64 : octetBasin 131072 100 3 54811 65536 148162 177147=true := by decide
private theorem basis_17_60 : octetBasin 131072 100 4 22043 32768 119177 177147=true := octet_join (by decide) basis_17_61 basis_17_64
private theorem basis_17_58 : octetBasin 131072 100 5 5659 16384 20402 59049=true := octet_join (by decide) basis_17_59 basis_17_60
private theorem basis_17_65 : octetBasin 131072 100 5 13851 16384 16642 19683=true := by decide
private theorem basis_17_57 : octetBasin 131072 100 6 5659 8192 13601 19683=true := octet_join (by decide) basis_17_58 basis_17_65
private theorem basis_17_55 : octetBasin 131072 100 7 1563 4096 2506 6561=true := octet_join (by decide) basis_17_56 basis_17_57
private theorem basis_17_67 : octetBasin 131072 100 6 3611 8192 8680 19683=true := by decide
private theorem basis_17_70 : octetBasin 131072 100 4 7707 32768 41674 177147=true := by decide
private theorem basis_17_73 : octetBasin 131072 100 2 24091 131072 879173 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=92726) (by decide)
  apply octet_step (z:=264059) (by decide)
  apply octet_step (z:=250651) (by decide)
  apply octet_step (z:=2141315) (by decide)
  apply octet_step (z:=225842) (by decide)
  apply octet_step (z:=71459) (by decide)
  apply octet_step (z:=7537) (by decide)
  exact octet_done (by decide)
private theorem basis_17_74 : octetBasin 131072 100 2 89627 131072 1090219 1594323=true := by decide
private theorem basis_17_72 : octetBasin 131072 100 3 24091 65536 586115 1594323=true := octet_join (by decide) basis_17_73 basis_17_74
private theorem basis_17_75 : octetBasin 131072 100 3 56859 65536 461092 531441=true := by decide
private theorem basis_17_71 : octetBasin 131072 100 4 24091 32768 390743 531441=true := octet_join (by decide) basis_17_72 basis_17_75
private theorem basis_17_69 : octetBasin 131072 100 5 7707 16384 83348 177147=true := octet_join (by decide) basis_17_70 basis_17_71
private theorem basis_17_76 : octetBasin 131072 100 5 15899 16384 57307 59049=true := by decide
private theorem basis_17_68 : octetBasin 131072 100 6 7707 8192 55565 59049=true := octet_join (by decide) basis_17_69 basis_17_76
private theorem basis_17_66 : octetBasin 131072 100 7 3611 4096 17360 19683=true := octet_join (by decide) basis_17_67 basis_17_68
private theorem basis_17_54 : octetBasin 131072 100 8 1563 2048 5012 6561=true := octet_join (by decide) basis_17_55 basis_17_66
private theorem basis_17_52 : octetBasin 131072 100 9 539 1024 1154 2187=true := octet_join (by decide) basis_17_53 basis_17_54
private theorem basis_17_14 : octetBasin 131072 100 10 27 512 121 2187=true := octet_join (by decide) basis_17_15 basis_17_52
private theorem basis_17_81 : octetBasin 131072 100 6 283 8192 2051 59049=true := by decide
private theorem basis_17_85 : octetBasin 131072 100 3 4379 65536 3947 59049=true := by decide
private theorem basis_17_87 : octetBasin 131072 100 2 37147 131072 150623 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=142975) (by decide)
  apply octet_step (z:=1221439) (by decide)
  apply octet_step (z:=3478241) (by decide)
  apply octet_step (z:=9904841) (by decide)
  apply octet_step (z:=3133954) (by decide)
  apply octet_step (z:=991604) (by decide)
  apply octet_step (z:=104584) (by decide)
  apply octet_step (z:=3677) (by decide)
  exact octet_done (by decide)
private theorem basis_17_88 : octetBasin 131072 100 2 102683 131072 138781 177147=true := by decide
private theorem basis_17_86 : octetBasin 131072 100 3 37147 65536 100415 177147=true := octet_join (by decide) basis_17_87 basis_17_88
private theorem basis_17_84 : octetBasin 131072 100 4 4379 32768 7894 59049=true := octet_join (by decide) basis_17_85 basis_17_86
private theorem basis_17_89 : octetBasin 131072 100 4 20763 32768 112256 177147=true := by decide
private theorem basis_17_83 : octetBasin 131072 100 5 4379 16384 15788 59049=true := octet_join (by decide) basis_17_84 basis_17_89
private theorem basis_17_90 : octetBasin 131072 100 5 12571 16384 15104 19683=true := by decide
private theorem basis_17_82 : octetBasin 131072 100 6 4379 8192 10525 19683=true := octet_join (by decide) basis_17_83 basis_17_90
private theorem basis_17_80 : octetBasin 131072 100 7 283 4096 1367 19683=true := octet_join (by decide) basis_17_81 basis_17_82
private theorem basis_17_91 : octetBasin 131072 100 7 2331 4096 3736 6561=true := by decide
private theorem basis_17_79 : octetBasin 131072 100 8 283 2048 911 6561=true := octet_join (by decide) basis_17_80 basis_17_91
private theorem basis_17_93 : octetBasin 131072 100 7 1307 4096 18863 59049=true := by decide
private theorem basis_17_96 : octetBasin 131072 100 5 3355 16384 12097 59049=true := by decide
private theorem basis_17_98 : octetBasin 131072 100 4 11547 32768 187298 531441=true := by decide
private theorem basis_17_100 : octetBasin 131072 100 3 27931 65536 75503 177147=true := by decide
private theorem basis_17_102 : octetBasin 131072 100 2 60699 131072 246115 531441=true := by decide
private theorem basis_17_103 : octetBasin 131072 100 2 126235 131072 1535507 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1457534) (by decide)
  apply octet_step (z:=4150561) (by decide)
  apply octet_step (z:=1313264) (by decide)
  apply octet_step (z:=415529) (by decide)
  apply octet_step (z:=1183288) (by decide)
  apply octet_step (z:=374402) (by decide)
  apply octet_step (z:=39488) (by decide)
  exact octet_done (by decide)
private theorem basis_17_101 : octetBasin 131072 100 3 60699 65536 492230 531441=true := octet_join (by decide) basis_17_102 basis_17_103
private theorem basis_17_99 : octetBasin 131072 100 4 27931 32768 151006 177147=true := octet_join (by decide) basis_17_100 basis_17_101
private theorem basis_17_97 : octetBasin 131072 100 5 11547 16384 124865 177147=true := octet_join (by decide) basis_17_98 basis_17_99
private theorem basis_17_95 : octetBasin 131072 100 6 3355 8192 24194 59049=true := octet_join (by decide) basis_17_96 basis_17_97
private theorem basis_17_104 : octetBasin 131072 100 6 7451 8192 17906 19683=true := by decide
private theorem basis_17_94 : octetBasin 131072 100 7 3355 4096 16129 19683=true := octet_join (by decide) basis_17_95 basis_17_104
private theorem basis_17_92 : octetBasin 131072 100 8 1307 2048 12575 19683=true := octet_join (by decide) basis_17_93 basis_17_94
private theorem basis_17_78 : octetBasin 131072 100 9 283 1024 1822 6561=true := octet_join (by decide) basis_17_79 basis_17_92
private theorem basis_17_107 : octetBasin 131072 100 7 795 4096 3827 19683=true := by decide
private theorem basis_17_111 : octetBasin 131072 100 4 2843 32768 46133 531441=true := by decide
private theorem basis_17_114 : octetBasin 131072 100 2 19227 131072 233891 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=74006) (by decide)
  apply octet_step (z:=23417) (by decide)
  apply octet_step (z:=66689) (by decide)
  apply octet_step (z:=63305) (by decide)
  apply octet_step (z:=60092) (by decide)
  apply octet_step (z:=57044) (by decide)
  apply octet_step (z:=2006) (by decide)
  exact octet_done (by decide)
private theorem basis_17_115 : octetBasin 131072 100 2 84763 131072 343684 531441=true := by decide
private theorem basis_17_113 : octetBasin 131072 100 3 19227 65536 155927 531441=true := octet_join (by decide) basis_17_114 basis_17_115
private theorem basis_17_116 : octetBasin 131072 100 3 51995 65536 140549 177147=true := by decide
private theorem basis_17_112 : octetBasin 131072 100 4 19227 32768 103951 177147=true := octet_join (by decide) basis_17_113 basis_17_116
private theorem basis_17_110 : octetBasin 131072 100 5 2843 16384 30755 177147=true := octet_join (by decide) basis_17_111 basis_17_112
private theorem basis_17_118 : octetBasin 131072 100 4 11035 32768 19888 59049=true := by decide
private theorem basis_17_120 : octetBasin 131072 100 3 27419 65536 74119 177147=true := by decide
private theorem basis_17_122 : octetBasin 131072 100 2 60187 131072 244039 531441=true := by decide
private theorem basis_17_123 : octetBasin 131072 100 2 125723 131072 1529279 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=13064591) (by decide)
  apply octet_step (z:=12401156) (by decide)
  apply octet_step (z:=1307935) (by decide)
  apply octet_step (z:=3724552) (by decide)
  apply octet_step (z:=392825) (by decide)
  apply octet_step (z:=1118636) (by decide)
  apply octet_step (z:=353945) (by decide)
  apply octet_step (z:=111991) (by decide)
  exact octet_done (by decide)
private theorem basis_17_121 : octetBasin 131072 100 3 60187 65536 488078 531441=true := octet_join (by decide) basis_17_122 basis_17_123
private theorem basis_17_119 : octetBasin 131072 100 4 27419 32768 148238 177147=true := octet_join (by decide) basis_17_120 basis_17_121
private theorem basis_17_117 : octetBasin 131072 100 5 11035 16384 39776 59049=true := octet_join (by decide) basis_17_118 basis_17_119
private theorem basis_17_109 : octetBasin 131072 100 6 2843 8192 20503 59049=true := octet_join (by decide) basis_17_110 basis_17_117
private theorem basis_17_127 : octetBasin 131072 100 3 6939 65536 168844 1594323=true := by decide
private theorem basis_17_129 : octetBasin 131072 100 2 39707 131072 4347026 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1375427) (by decide)
  apply octet_step (z:=1305584) (by decide)
  apply octet_step (z:=413099) (by decide)
  apply octet_step (z:=392123) (by decide)
  apply octet_step (z:=372212) (by decide)
  apply octet_step (z:=117773) (by decide)
  apply octet_step (z:=12422) (by decide)
  exact octet_done (by decide)
private theorem basis_17_130 : octetBasin 131072 100 2 105243 131072 3840493 4782969=true := by decide
private theorem basis_17_128 : octetBasin 131072 100 3 39707 65536 2898017 4782969=true := octet_join (by decide) basis_17_129 basis_17_130
private theorem basis_17_126 : octetBasin 131072 100 4 6939 32768 337688 1594323=true := octet_join (by decide) basis_17_127 basis_17_128
private theorem basis_17_131 : octetBasin 131072 100 4 23323 32768 378283 531441=true := by decide
private theorem basis_17_125 : octetBasin 131072 100 5 6939 16384 225125 531441=true := octet_join (by decide) basis_17_126 basis_17_131
private theorem basis_17_135 : octetBasin 131072 100 2 15131 131072 552203 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=174721) (by decide)
  apply octet_step (z:=165851) (by decide)
  apply octet_step (z:=157430) (by decide)
  apply octet_step (z:=149438) (by decide)
  apply octet_step (z:=141851) (by decide)
  apply octet_step (z:=1211840) (by decide)
  apply octet_step (z:=42605) (by decide)
  apply octet_step (z:=40445) (by decide)
  apply octet_step (z:=115181) (by decide)
  apply octet_step (z:=36445) (by decide)
  apply octet_step (z:=3844) (by decide)
  exact octet_done (by decide)
private theorem basis_17_136 : octetBasin 131072 100 2 80667 131072 981229 1594323=true := by decide
private theorem basis_17_134 : octetBasin 131072 100 3 15131 65536 368135 1594323=true := octet_join (by decide) basis_17_135 basis_17_136
private theorem basis_17_137 : octetBasin 131072 100 3 47899 65536 388432 531441=true := by decide
private theorem basis_17_133 : octetBasin 131072 100 4 15131 32768 245423 531441=true := octet_join (by decide) basis_17_134 basis_17_137
private theorem basis_17_138 : octetBasin 131072 100 4 31515 32768 170381 177147=true := by decide
private theorem basis_17_132 : octetBasin 131072 100 5 15131 16384 163615 177147=true := octet_join (by decide) basis_17_133 basis_17_138
private theorem basis_17_124 : octetBasin 131072 100 6 6939 8192 150083 177147=true := octet_join (by decide) basis_17_125 basis_17_132
private theorem basis_17_108 : octetBasin 131072 100 7 2843 4096 41006 59049=true := octet_join (by decide) basis_17_109 basis_17_124
private theorem basis_17_106 : octetBasin 131072 100 8 795 2048 7654 19683=true := octet_join (by decide) basis_17_107 basis_17_108
private theorem basis_17_143 : octetBasin 131072 100 4 1819 32768 88573 1594323=true := by decide
private theorem basis_17_146 : octetBasin 131072 100 2 18203 131072 664301 4782969=true := by decide
private theorem basis_17_147 : octetBasin 131072 100 2 83739 131072 9167357 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=26105489) (by decide)
  apply octet_step (z:=8259941) (by decide)
  apply octet_step (z:=871166) (by decide)
  apply octet_step (z:=7442360) (by decide)
  apply octet_step (z:=784937) (by decide)
  apply octet_step (z:=2235235) (by decide)
  apply octet_step (z:=235748) (by decide)
  apply octet_step (z:=74594) (by decide)
  exact octet_done (by decide)
private theorem basis_17_145 : octetBasin 131072 100 3 18203 65536 1328602 4782969=true := octet_join (by decide) basis_17_146 basis_17_147
private theorem basis_17_149 : octetBasin 131072 100 2 50971 131072 5580130 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=588530) (by decide)
  apply octet_step (z:=558647) (by decide)
  apply octet_step (z:=1590839) (by decide)
  apply octet_step (z:=4530167) (by decide)
  apply octet_step (z:=4300121) (by decide)
  apply octet_step (z:=1360586) (by decide)
  apply octet_step (z:=143500) (by decide)
  apply octet_step (z:=5045) (by decide)
  exact octet_done (by decide)
private theorem basis_17_150 : octetBasin 131072 100 2 116507 131072 38263751 43046721=true := by
  apply octet_single (by decide)
  apply octet_step (z:=36320671) (by decide)
  apply octet_step (z:=310286366) (by decide)
  apply octet_step (z:=98176546) (by decide)
  apply octet_step (z:=10354558) (by decide)
  apply octet_step (z:=29486227) (by decide)
  apply octet_step (z:=9329627) (by decide)
  apply octet_step (z:=8855858) (by decide)
  apply octet_step (z:=2802050) (by decide)
  apply octet_step (z:=295529) (by decide)
  apply octet_step (z:=280523) (by decide)
  apply octet_step (z:=88760) (by decide)
  exact octet_done (by decide)
private theorem basis_17_148 : octetBasin 131072 100 3 50971 65536 11160260 14348907=true := octet_join (by decide) basis_17_149 basis_17_150
private theorem basis_17_144 : octetBasin 131072 100 4 18203 32768 2657204 4782969=true := octet_join (by decide) basis_17_145 basis_17_148
private theorem basis_17_142 : octetBasin 131072 100 5 1819 16384 177146 1594323=true := octet_join (by decide) basis_17_143 basis_17_144
private theorem basis_17_151 : octetBasin 131072 100 5 10011 16384 324769 531441=true := by decide
private theorem basis_17_141 : octetBasin 131072 100 6 1819 8192 118097 531441=true := octet_join (by decide) basis_17_142 basis_17_151
private theorem basis_17_152 : octetBasin 131072 100 6 5915 8192 127939 177147=true := by decide
private theorem basis_17_140 : octetBasin 131072 100 7 1819 4096 78731 177147=true := octet_join (by decide) basis_17_141 basis_17_152
private theorem basis_17_155 : octetBasin 131072 100 5 3867 16384 13942 59049=true := by decide
private theorem basis_17_158 : octetBasin 131072 100 3 12059 65536 32600 177147=true := by decide
private theorem basis_17_160 : octetBasin 131072 100 2 44827 131072 545282 1594323=true := by decide
private theorem basis_17_161 : octetBasin 131072 100 2 110363 131072 447481 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=424759) (by decide)
  apply octet_step (z:=1209572) (by decide)
  apply octet_step (z:=382718) (by decide)
  apply octet_step (z:=3269564) (by decide)
  apply octet_step (z:=3103535) (by decide)
  apply octet_step (z:=8837804) (by decide)
  apply octet_step (z:=2796338) (by decide)
  apply octet_step (z:=884780) (by decide)
  apply octet_step (z:=93317) (by decide)
  exact octet_done (by decide)
private theorem basis_17_159 : octetBasin 131072 100 3 44827 65536 363521 531441=true := octet_join (by decide) basis_17_160 basis_17_161
private theorem basis_17_157 : octetBasin 131072 100 4 12059 32768 65200 177147=true := octet_join (by decide) basis_17_158 basis_17_159
private theorem basis_17_162 : octetBasin 131072 100 4 28443 32768 461321 531441=true := by decide
private theorem basis_17_156 : octetBasin 131072 100 5 12059 16384 130400 177147=true := octet_join (by decide) basis_17_157 basis_17_162
private theorem basis_17_154 : octetBasin 131072 100 6 3867 8192 27884 59049=true := octet_join (by decide) basis_17_155 basis_17_156
private theorem basis_17_167 : octetBasin 131072 100 2 7963 131072 96878 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=91961) (by decide)
  apply octet_step (z:=87293) (by decide)
  apply octet_step (z:=248588) (by decide)
  apply octet_step (z:=26219) (by decide)
  apply octet_step (z:=24889) (by decide)
  apply octet_step (z:=23627) (by decide)
  apply octet_step (z:=2492) (by decide)
  exact octet_done (by decide)
private theorem basis_17_168 : octetBasin 131072 100 2 73499 131072 298013 531441=true := by decide
private theorem basis_17_166 : octetBasin 131072 100 3 7963 65536 64585 531441=true := octet_join (by decide) basis_17_167 basis_17_168
private theorem basis_17_169 : octetBasin 131072 100 3 40731 65536 990917 1594323=true := by decide
private theorem basis_17_165 : octetBasin 131072 100 4 7963 32768 129170 531441=true := octet_join (by decide) basis_17_166 basis_17_169
private theorem basis_17_171 : octetBasin 131072 100 3 24347 65536 65815 177147=true := by decide
private theorem basis_17_173 : octetBasin 131072 100 2 57115 131072 231583 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1978415) (by decide)
  apply octet_step (z:=5633849) (by decide)
  apply octet_step (z:=5347757) (by decide)
  apply octet_step (z:=1692065) (by decide)
  apply octet_step (z:=1606142) (by decide)
  apply octet_step (z:=13721237) (by decide)
  apply octet_step (z:=1447163) (by decide)
  apply octet_step (z:=4121027) (by decide)
  apply octet_step (z:=3911759) (by decide)
  apply octet_step (z:=3713116) (by decide)
  apply octet_step (z:=391618) (by decide)
  apply octet_step (z:=371735) (by decide)
  apply octet_step (z:=117620) (by decide)
  apply octet_step (z:=12406) (by decide)
  exact octet_done (by decide)
private theorem basis_17_174 : octetBasin 131072 100 2 122651 131072 1491911 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1416151) (by decide)
  apply octet_step (z:=1344239) (by decide)
  apply octet_step (z:=11483801) (by decide)
  apply octet_step (z:=3633547) (by decide)
  apply octet_step (z:=3449033) (by decide)
  apply octet_step (z:=1091296) (by decide)
  apply octet_step (z:=115100) (by decide)
  exact octet_done (by decide)
private theorem basis_17_172 : octetBasin 131072 100 3 57115 65536 463166 531441=true := octet_join (by decide) basis_17_173 basis_17_174
private theorem basis_17_170 : octetBasin 131072 100 4 24347 32768 131630 177147=true := octet_join (by decide) basis_17_171 basis_17_172
private theorem basis_17_164 : octetBasin 131072 100 5 7963 16384 86113 177147=true := octet_join (by decide) basis_17_165 basis_17_170
private theorem basis_17_177 : octetBasin 131072 100 3 16155 65536 131015 531441=true := by decide
private theorem basis_17_179 : octetBasin 131072 100 2 48923 131072 1785311 4782969=true := by decide
private theorem basis_17_180 : octetBasin 131072 100 2 114459 131072 1392265 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=3964697) (by decide)
  apply octet_step (z:=3763367) (by decide)
  apply octet_step (z:=10716779) (by decide)
  apply octet_step (z:=10172569) (by decide)
  apply octet_step (z:=3218665) (by decide)
  apply octet_step (z:=9165656) (by decide)
  apply octet_step (z:=966691) (by decide)
  apply octet_step (z:=101956) (by decide)
  exact octet_done (by decide)
private theorem basis_17_178 : octetBasin 131072 100 3 48923 65536 1190207 1594323=true := octet_join (by decide) basis_17_179 basis_17_180
private theorem basis_17_176 : octetBasin 131072 100 4 16155 32768 262030 531441=true := octet_join (by decide) basis_17_177 basis_17_178
private theorem basis_17_181 : octetBasin 131072 100 4 32539 32768 1583252 1594323=true := by decide
private theorem basis_17_175 : octetBasin 131072 100 5 16155 16384 524060 531441=true := octet_join (by decide) basis_17_176 basis_17_181
private theorem basis_17_163 : octetBasin 131072 100 6 7963 8192 172226 177147=true := octet_join (by decide) basis_17_164 basis_17_175
private theorem basis_17_153 : octetBasin 131072 100 7 3867 4096 55768 59049=true := octet_join (by decide) basis_17_154 basis_17_163
private theorem basis_17_139 : octetBasin 131072 100 8 1819 2048 52487 59049=true := octet_join (by decide) basis_17_140 basis_17_153
private theorem basis_17_105 : octetBasin 131072 100 9 795 1024 15308 19683=true := octet_join (by decide) basis_17_106 basis_17_139
private theorem basis_17_77 : octetBasin 131072 100 10 283 512 3644 6561=true := octet_join (by decide) basis_17_78 basis_17_105
private theorem basis_17_13 : octetBasin 131072 100 11 27 256 242 2187=true := octet_join (by decide) basis_17_14 basis_17_77
private theorem basis_17_185 : octetBasin 131072 100 8 155 2048 167 2187=true := by decide
private theorem basis_17_187 : octetBasin 131072 100 7 1179 4096 1891 6561=true := by decide
private theorem basis_17_191 : octetBasin 131072 100 4 3227 32768 17455 177147=true := by decide
private theorem basis_17_193 : octetBasin 131072 100 3 19611 65536 159043 531441=true := by decide
private theorem basis_17_195 : octetBasin 131072 100 2 52379 131072 1911437 4782969=true := by decide
private theorem basis_17_196 : octetBasin 131072 100 2 117915 131072 1434307 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1361474) (by decide)
  apply octet_step (z:=430780) (by decide)
  apply octet_step (z:=408908) (by decide)
  apply octet_step (z:=129383) (by decide)
  apply octet_step (z:=1105325) (by decide)
  apply octet_step (z:=349733) (by decide)
  apply octet_step (z:=110659) (by decide)
  exact octet_done (by decide)
private theorem basis_17_194 : octetBasin 131072 100 3 52379 65536 1274291 1594323=true := octet_join (by decide) basis_17_195 basis_17_196
private theorem basis_17_192 : octetBasin 131072 100 4 19611 32768 318086 531441=true := octet_join (by decide) basis_17_193 basis_17_194
private theorem basis_17_190 : octetBasin 131072 100 5 3227 16384 34910 177147=true := octet_join (by decide) basis_17_191 basis_17_192
private theorem basis_17_197 : octetBasin 131072 100 5 11419 16384 41161 59049=true := by decide
private theorem basis_17_189 : octetBasin 131072 100 6 3227 8192 23273 59049=true := octet_join (by decide) basis_17_190 basis_17_197
private theorem basis_17_198 : octetBasin 131072 100 6 7323 8192 17599 19683=true := by decide
private theorem basis_17_188 : octetBasin 131072 100 7 3227 4096 15515 19683=true := octet_join (by decide) basis_17_189 basis_17_198
private theorem basis_17_186 : octetBasin 131072 100 8 1179 2048 3782 6561=true := octet_join (by decide) basis_17_187 basis_17_188
private theorem basis_17_184 : octetBasin 131072 100 9 155 1024 334 2187=true := octet_join (by decide) basis_17_185 basis_17_186
private theorem basis_17_202 : octetBasin 131072 100 6 667 8192 4819 59049=true := by decide
private theorem basis_17_205 : octetBasin 131072 100 4 4763 32768 231821 1594323=true := by decide
private theorem basis_17_207 : octetBasin 131072 100 3 21147 65536 171497 531441=true := by decide
private theorem basis_17_209 : octetBasin 131072 100 2 53915 131072 1967480 4782969=true := by decide
private theorem basis_17_210 : octetBasin 131072 100 2 119451 131072 1452988 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1379207) (by decide)
  apply octet_step (z:=436390) (by decide)
  apply octet_step (z:=414233) (by decide)
  apply octet_step (z:=393200) (by decide)
  apply octet_step (z:=124415) (by decide)
  apply octet_step (z:=3188645) (by decide)
  apply octet_step (z:=3026726) (by decide)
  apply octet_step (z:=957676) (by decide)
  apply octet_step (z:=303016) (by decide)
  apply octet_step (z:=3551) (by decide)
  exact octet_done (by decide)
private theorem basis_17_208 : octetBasin 131072 100 3 53915 65536 1311653 1594323=true := octet_join (by decide) basis_17_209 basis_17_210
private theorem basis_17_206 : octetBasin 131072 100 4 21147 32768 342994 531441=true := octet_join (by decide) basis_17_207 basis_17_208
private theorem basis_17_204 : octetBasin 131072 100 5 4763 16384 154547 531441=true := octet_join (by decide) basis_17_205 basis_17_206
private theorem basis_17_213 : octetBasin 131072 100 3 12955 65536 105067 531441=true := by decide
private theorem basis_17_215 : octetBasin 131072 100 2 45723 131072 1668545 4782969=true := by decide
private theorem basis_17_216 : octetBasin 131072 100 2 111259 131072 1353343 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=11561575) (by decide)
  apply octet_step (z:=98770184) (by decide)
  apply octet_step (z:=10417169) (by decide)
  apply octet_step (z:=1098686) (by decide)
  apply octet_step (z:=1042895) (by decide)
  apply octet_step (z:=2969810) (by decide)
  apply octet_step (z:=2819002) (by decide)
  apply octet_step (z:=297317) (by decide)
  apply octet_step (z:=31358) (by decide)
  exact octet_done (by decide)
private theorem basis_17_214 : octetBasin 131072 100 3 45723 65536 1112363 1594323=true := octet_join (by decide) basis_17_215 basis_17_216
private theorem basis_17_212 : octetBasin 131072 100 4 12955 32768 210134 531441=true := octet_join (by decide) basis_17_213 basis_17_214
private theorem basis_17_217 : octetBasin 131072 100 4 29339 32768 158618 177147=true := by decide
private theorem basis_17_211 : octetBasin 131072 100 5 12955 16384 140089 177147=true := octet_join (by decide) basis_17_212 basis_17_217
private theorem basis_17_203 : octetBasin 131072 100 6 4763 8192 103031 177147=true := octet_join (by decide) basis_17_204 basis_17_211
private theorem basis_17_201 : octetBasin 131072 100 7 667 4096 9638 59049=true := octet_join (by decide) basis_17_202 basis_17_203
private theorem basis_17_219 : octetBasin 131072 100 6 2715 8192 6527 19683=true := by decide
private theorem basis_17_221 : octetBasin 131072 100 5 6811 16384 24553 59049=true := by decide
private theorem basis_17_224 : octetBasin 131072 100 3 15003 65536 121675 531441=true := by decide
private theorem basis_17_226 : octetBasin 131072 100 2 47771 131072 1743281 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=183862) (by decide)
  apply octet_step (z:=523583) (by decide)
  apply octet_step (z:=1490987) (by decide)
  apply octet_step (z:=471758) (by decide)
  apply octet_step (z:=1343411) (by decide)
  apply octet_step (z:=141688) (by decide)
  apply octet_step (z:=44833) (by decide)
  exact octet_done (by decide)
private theorem basis_17_227 : octetBasin 131072 100 2 113307 131072 1378255 1594323=true := by decide
private theorem basis_17_225 : octetBasin 131072 100 3 47771 65536 1162187 1594323=true := octet_join (by decide) basis_17_226 basis_17_227
private theorem basis_17_223 : octetBasin 131072 100 4 15003 32768 243350 531441=true := octet_join (by decide) basis_17_224 basis_17_225
private theorem basis_17_230 : octetBasin 131072 100 2 31387 131072 127268 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=40270) (by decide)
  apply octet_step (z:=38227) (by decide)
  apply octet_step (z:=108863) (by decide)
  apply octet_step (z:=310007) (by decide)
  apply octet_step (z:=294266) (by decide)
  apply octet_step (z:=93109) (by decide)
  apply octet_step (z:=9821) (by decide)
  exact octet_done (by decide)
private theorem basis_17_231 : octetBasin 131072 100 2 96923 131072 130996 177147=true := by decide
private theorem basis_17_229 : octetBasin 131072 100 3 31387 65536 84845 177147=true := octet_join (by decide) basis_17_230 basis_17_231
private theorem basis_17_232 : octetBasin 131072 100 3 64155 65536 520256 531441=true := by decide
private theorem basis_17_228 : octetBasin 131072 100 4 31387 32768 169690 177147=true := octet_join (by decide) basis_17_229 basis_17_232
private theorem basis_17_222 : octetBasin 131072 100 5 15003 16384 162233 177147=true := octet_join (by decide) basis_17_223 basis_17_228
private theorem basis_17_220 : octetBasin 131072 100 6 6811 8192 49106 59049=true := octet_join (by decide) basis_17_221 basis_17_222
private theorem basis_17_218 : octetBasin 131072 100 7 2715 4096 13054 19683=true := octet_join (by decide) basis_17_219 basis_17_220
private theorem basis_17_200 : octetBasin 131072 100 8 667 2048 6425 19683=true := octet_join (by decide) basis_17_201 basis_17_218
private theorem basis_17_234 : octetBasin 131072 100 7 1691 4096 2711 6561=true := by decide
private theorem basis_17_235 : octetBasin 131072 100 7 3739 4096 17975 19683=true := by decide
private theorem basis_17_233 : octetBasin 131072 100 8 1691 2048 5422 6561=true := octet_join (by decide) basis_17_234 basis_17_235
private theorem basis_17_199 : octetBasin 131072 100 9 667 1024 4283 6561=true := octet_join (by decide) basis_17_200 basis_17_233
private theorem basis_17_183 : octetBasin 131072 100 10 155 512 668 2187=true := octet_join (by decide) basis_17_184 basis_17_199
private theorem basis_17_238 : octetBasin 131072 100 8 411 2048 1322 6561=true := by decide
private theorem basis_17_239 : octetBasin 131072 100 8 1435 2048 1534 2187=true := by decide
private theorem basis_17_237 : octetBasin 131072 100 9 411 1024 881 2187=true := octet_join (by decide) basis_17_238 basis_17_239
private theorem basis_17_240 : octetBasin 131072 100 9 923 1024 658 729=true := by decide
private theorem basis_17_236 : octetBasin 131072 100 10 411 512 587 729=true := octet_join (by decide) basis_17_237 basis_17_240
private theorem basis_17_182 : octetBasin 131072 100 11 155 256 445 729=true := octet_join (by decide) basis_17_183 basis_17_236
private theorem basis_17_12 : octetBasin 131072 100 12 27 128 161 729=true := octet_join (by decide) basis_17_13 basis_17_182
private theorem basis_17_246 : octetBasin 131072 100 7 91 4096 445 19683=true := by decide
private theorem basis_17_247 : octetBasin 131072 100 7 2139 4096 30860 59049=true := by decide
private theorem basis_17_245 : octetBasin 131072 100 8 91 2048 890 19683=true := octet_join (by decide) basis_17_246 basis_17_247
private theorem basis_17_248 : octetBasin 131072 100 8 1115 2048 3577 6561=true := by decide
private theorem basis_17_244 : octetBasin 131072 100 9 91 1024 593 6561=true := octet_join (by decide) basis_17_245 basis_17_248
private theorem basis_17_250 : octetBasin 131072 100 8 603 2048 1937 6561=true := by decide
private theorem basis_17_251 : octetBasin 131072 100 8 1627 2048 1739 2187=true := by decide
private theorem basis_17_249 : octetBasin 131072 100 9 603 1024 1291 2187=true := octet_join (by decide) basis_17_250 basis_17_251
private theorem basis_17_243 : octetBasin 131072 100 10 91 512 395 2187=true := octet_join (by decide) basis_17_244 basis_17_249
private theorem basis_17_253 : octetBasin 131072 100 9 347 1024 248 729=true := by decide
private theorem basis_17_259 : octetBasin 131072 100 4 859 32768 1552 59049=true := by decide
private theorem basis_17_261 : octetBasin 131072 100 3 17243 65536 46615 177147=true := by decide
private theorem basis_17_263 : octetBasin 131072 100 2 50011 131072 202783 531441=true := by decide
private theorem basis_17_264 : octetBasin 131072 100 2 115547 131072 1405511 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=4002416) (by decide)
  apply octet_step (z:=422131) (by decide)
  apply octet_step (z:=400697) (by decide)
  apply octet_step (z:=380351) (by decide)
  apply octet_step (z:=3249335) (by decide)
  apply octet_step (z:=3084331) (by decide)
  apply octet_step (z:=975902) (by decide)
  apply octet_step (z:=308782) (by decide)
  apply octet_step (z:=32567) (by decide)
  exact octet_done (by decide)
private theorem basis_17_262 : octetBasin 131072 100 3 50011 65536 405566 531441=true := octet_join (by decide) basis_17_263 basis_17_264
private theorem basis_17_260 : octetBasin 131072 100 4 17243 32768 93230 177147=true := octet_join (by decide) basis_17_261 basis_17_262
private theorem basis_17_258 : octetBasin 131072 100 5 859 16384 3104 59049=true := octet_join (by decide) basis_17_259 basis_17_260
private theorem basis_17_265 : octetBasin 131072 100 5 9051 16384 10876 19683=true := by decide
private theorem basis_17_257 : octetBasin 131072 100 6 859 8192 2069 19683=true := octet_join (by decide) basis_17_258 basis_17_265
private theorem basis_17_266 : octetBasin 131072 100 6 4955 8192 3970 6561=true := by decide
private theorem basis_17_256 : octetBasin 131072 100 7 859 4096 1379 6561=true := octet_join (by decide) basis_17_257 basis_17_266
private theorem basis_17_267 : octetBasin 131072 100 7 2907 4096 1553 2187=true := by decide
private theorem basis_17_255 : octetBasin 131072 100 8 859 2048 919 2187=true := octet_join (by decide) basis_17_256 basis_17_267
private theorem basis_17_269 : octetBasin 131072 100 7 1883 4096 3019 6561=true := by decide
private theorem basis_17_272 : octetBasin 131072 100 5 3931 16384 42524 177147=true := by decide
private theorem basis_17_275 : octetBasin 131072 100 3 12123 65536 98324 531441=true := by decide
private theorem basis_17_277 : octetBasin 131072 100 2 44891 131072 60674 177147=true := by decide
private theorem basis_17_278 : octetBasin 131072 100 2 110427 131072 447743 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=11475188) (by decide)
  apply octet_step (z:=3630824) (by decide)
  apply octet_step (z:=382940) (by decide)
  apply octet_step (z:=121166) (by decide)
  apply octet_step (z:=115015) (by decide)
  apply octet_step (z:=327527) (by decide)
  apply octet_step (z:=2798063) (by decide)
  apply octet_step (z:=23903774) (by decide)
  apply octet_step (z:=7563304) (by decide)
  apply octet_step (z:=265898) (by decide)
  apply octet_step (z:=3116) (by decide)
  exact octet_done (by decide)
private theorem basis_17_276 : octetBasin 131072 100 3 44891 65536 121348 177147=true := octet_join (by decide) basis_17_277 basis_17_278
private theorem basis_17_274 : octetBasin 131072 100 4 12123 32768 65549 177147=true := octet_join (by decide) basis_17_275 basis_17_276
private theorem basis_17_279 : octetBasin 131072 100 4 28507 32768 51374 59049=true := by decide
private theorem basis_17_273 : octetBasin 131072 100 5 12123 16384 43699 59049=true := octet_join (by decide) basis_17_274 basis_17_279
private theorem basis_17_271 : octetBasin 131072 100 6 3931 8192 28349 59049=true := octet_join (by decide) basis_17_272 basis_17_273
private theorem basis_17_280 : octetBasin 131072 100 6 8027 8192 19291 19683=true := by decide
private theorem basis_17_270 : octetBasin 131072 100 7 3931 4096 18899 19683=true := octet_join (by decide) basis_17_271 basis_17_280
private theorem basis_17_268 : octetBasin 131072 100 8 1883 2048 6038 6561=true := octet_join (by decide) basis_17_269 basis_17_270
private theorem basis_17_254 : octetBasin 131072 100 9 859 1024 1838 2187=true := octet_join (by decide) basis_17_255 basis_17_268
private theorem basis_17_252 : octetBasin 131072 100 10 347 512 496 729=true := octet_join (by decide) basis_17_253 basis_17_254
private theorem basis_17_242 : octetBasin 131072 100 11 91 256 263 729=true := octet_join (by decide) basis_17_243 basis_17_252
private theorem basis_17_281 : octetBasin 131072 100 11 219 256 209 243=true := by decide
private theorem basis_17_241 : octetBasin 131072 100 12 91 128 175 243=true := octet_join (by decide) basis_17_242 basis_17_281
private theorem basis_17_11 : octetBasin 131072 100 13 27 64 107 243=true := octet_join (by decide) basis_17_12 basis_17_241
private theorem basis_17_283 : octetBasin 131072 100 12 59 128 38 81=true := by decide
private theorem basis_17_285 : octetBasin 131072 100 11 123 256 118 243=true := by decide
private theorem basis_17_294 : octetBasin 131072 100 3 251 65536 2051 531441=true := by decide
private theorem basis_17_296 : octetBasin 131072 100 2 33019 131072 133886 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1143800) (by decide)
  apply octet_step (z:=1085723) (by decide)
  apply octet_step (z:=9275309) (by decide)
  apply octet_step (z:=2934767) (by decide)
  apply octet_step (z:=25071632) (by decide)
  apply octet_step (z:=881425) (by decide)
  apply octet_step (z:=92963) (by decide)
  apply octet_step (z:=9805) (by decide)
  exact octet_done (by decide)
private theorem basis_17_297 : octetBasin 131072 100 2 98555 131072 133202 177147=true := by decide
private theorem basis_17_295 : octetBasin 131072 100 3 33019 65536 89257 177147=true := octet_join (by decide) basis_17_296 basis_17_297
private theorem basis_17_293 : octetBasin 131072 100 4 251 32768 1367 177147=true := octet_join (by decide) basis_17_294 basis_17_295
private theorem basis_17_298 : octetBasin 131072 100 4 16635 32768 29980 59049=true := by decide
private theorem basis_17_292 : octetBasin 131072 100 5 251 16384 911 59049=true := octet_join (by decide) basis_17_293 basis_17_298
private theorem basis_17_299 : octetBasin 131072 100 5 8443 16384 91307 177147=true := by decide
private theorem basis_17_291 : octetBasin 131072 100 6 251 8192 1822 59049=true := octet_join (by decide) basis_17_292 basis_17_299
private theorem basis_17_301 : octetBasin 131072 100 5 4347 16384 47020 177147=true := by decide
private theorem basis_17_304 : octetBasin 131072 100 3 12539 65536 305086 1594323=true := by decide
private theorem basis_17_306 : octetBasin 131072 100 2 45307 131072 4960115 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1569412) (by decide)
  apply octet_step (z:=496574) (by decide)
  apply octet_step (z:=471359) (by decide)
  apply octet_step (z:=1342271) (by decide)
  apply octet_step (z:=3822329) (by decide)
  apply octet_step (z:=3628228) (by decide)
  apply octet_step (z:=127555) (by decide)
  apply octet_step (z:=40360) (by decide)
  exact octet_done (by decide)
private theorem basis_17_307 : octetBasin 131072 100 2 110843 131072 4044856 4782969=true := by decide
private theorem basis_17_305 : octetBasin 131072 100 3 45307 65536 3306743 4782969=true := octet_join (by decide) basis_17_306 basis_17_307
private theorem basis_17_303 : octetBasin 131072 100 4 12539 32768 610172 1594323=true := octet_join (by decide) basis_17_304 basis_17_305
private theorem basis_17_310 : octetBasin 131072 100 2 28923 131072 1055501 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=111323) (by decide)
  apply octet_step (z:=105671) (by decide)
  apply octet_step (z:=100306) (by decide)
  apply octet_step (z:=95215) (by decide)
  apply octet_step (z:=813428) (by decide)
  apply octet_step (z:=85792) (by decide)
  apply octet_step (z:=3017) (by decide)
  exact octet_done (by decide)
private theorem basis_17_311 : octetBasin 131072 100 2 94459 131072 1148995 1594323=true := by decide
private theorem basis_17_309 : octetBasin 131072 100 3 28923 65536 703667 1594323=true := octet_join (by decide) basis_17_310 basis_17_311
private theorem basis_17_312 : octetBasin 131072 100 3 61691 65536 500276 531441=true := by decide
private theorem basis_17_308 : octetBasin 131072 100 4 28923 32768 469111 531441=true := octet_join (by decide) basis_17_309 basis_17_312
private theorem basis_17_302 : octetBasin 131072 100 5 12539 16384 406781 531441=true := octet_join (by decide) basis_17_303 basis_17_308
private theorem basis_17_300 : octetBasin 131072 100 6 4347 8192 94040 177147=true := octet_join (by decide) basis_17_301 basis_17_302
private theorem basis_17_290 : octetBasin 131072 100 7 251 4096 3644 59049=true := octet_join (by decide) basis_17_291 basis_17_300
private theorem basis_17_313 : octetBasin 131072 100 7 2299 4096 11056 19683=true := by decide
private theorem basis_17_289 : octetBasin 131072 100 8 251 2048 2429 19683=true := octet_join (by decide) basis_17_290 basis_17_313
private theorem basis_17_315 : octetBasin 131072 100 7 1275 4096 2045 6561=true := by decide
private theorem basis_17_318 : octetBasin 131072 100 5 3323 16384 11983 59049=true := by decide
private theorem basis_17_320 : octetBasin 131072 100 4 11515 32768 186785 531441=true := by decide
private theorem basis_17_323 : octetBasin 131072 100 2 27899 131072 339380 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=35795) (by decide)
  apply octet_step (z:=33979) (by decide)
  apply octet_step (z:=32255) (by decide)
  apply octet_step (z:=826685) (by decide)
  apply octet_step (z:=261569) (by decide)
  apply octet_step (z:=82763) (by decide)
  apply octet_step (z:=8729) (by decide)
  exact octet_done (by decide)
private theorem basis_17_324 : octetBasin 131072 100 2 93435 131072 378847 531441=true := by decide
private theorem basis_17_322 : octetBasin 131072 100 3 27899 65536 226253 531441=true := octet_join (by decide) basis_17_323 basis_17_324
private theorem basis_17_325 : octetBasin 131072 100 3 60667 65536 163991 177147=true := by decide
private theorem basis_17_321 : octetBasin 131072 100 4 27899 32768 150835 177147=true := octet_join (by decide) basis_17_322 basis_17_325
private theorem basis_17_319 : octetBasin 131072 100 5 11515 16384 124523 177147=true := octet_join (by decide) basis_17_320 basis_17_321
private theorem basis_17_317 : octetBasin 131072 100 6 3323 8192 23966 59049=true := octet_join (by decide) basis_17_318 basis_17_319
private theorem basis_17_327 : octetBasin 131072 100 5 7419 16384 8915 19683=true := by decide
private theorem basis_17_329 : octetBasin 131072 100 4 15611 32768 28135 59049=true := by decide
private theorem basis_17_331 : octetBasin 131072 100 3 31995 65536 259469 531441=true := by decide
private theorem basis_17_333 : octetBasin 131072 100 2 64763 131072 262595 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=249263) (by decide)
  apply octet_step (z:=236606) (by decide)
  apply octet_step (z:=673778) (by decide)
  apply octet_step (z:=639566) (by decide)
  apply octet_step (z:=607090) (by decide)
  apply octet_step (z:=192088) (by decide)
  apply octet_step (z:=20260) (by decide)
  exact octet_done (by decide)
private theorem basis_17_334 : octetBasin 131072 100 2 130299 131072 176105 177147=true := by decide
private theorem basis_17_332 : octetBasin 131072 100 3 64763 65536 175063 177147=true := octet_join (by decide) basis_17_333 basis_17_334
private theorem basis_17_330 : octetBasin 131072 100 4 31995 32768 172979 177147=true := octet_join (by decide) basis_17_331 basis_17_332
private theorem basis_17_328 : octetBasin 131072 100 5 15611 16384 56270 59049=true := octet_join (by decide) basis_17_329 basis_17_330
private theorem basis_17_326 : octetBasin 131072 100 6 7419 8192 17830 19683=true := octet_join (by decide) basis_17_327 basis_17_328
private theorem basis_17_316 : octetBasin 131072 100 7 3323 4096 15977 19683=true := octet_join (by decide) basis_17_317 basis_17_326
private theorem basis_17_314 : octetBasin 131072 100 8 1275 2048 4090 6561=true := octet_join (by decide) basis_17_315 basis_17_316
private theorem basis_17_288 : octetBasin 131072 100 9 251 1024 1619 6561=true := octet_join (by decide) basis_17_289 basis_17_314
private theorem basis_17_336 : octetBasin 131072 100 8 763 2048 2450 6561=true := by decide
private theorem basis_17_337 : octetBasin 131072 100 8 1787 2048 1910 2187=true := by decide
private theorem basis_17_335 : octetBasin 131072 100 9 763 1024 1633 2187=true := octet_join (by decide) basis_17_336 basis_17_337
private theorem basis_17_287 : octetBasin 131072 100 10 251 512 1079 2187=true := octet_join (by decide) basis_17_288 basis_17_335
private theorem basis_17_339 : octetBasin 131072 100 9 507 1024 362 729=true := by decide
private theorem basis_17_341 : octetBasin 131072 100 8 1019 2048 1090 2187=true := by decide
private theorem basis_17_346 : octetBasin 131072 100 4 2043 32768 11056 177147=true := by decide
private theorem basis_17_349 : octetBasin 131072 100 2 18427 131072 224167 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=638354) (by decide)
  apply octet_step (z:=201980) (by decide)
  apply octet_step (z:=575180) (by decide)
  apply octet_step (z:=60664) (by decide)
  apply octet_step (z:=57590) (by decide)
  apply octet_step (z:=54668) (by decide)
  apply octet_step (z:=1922) (by decide)
  exact octet_done (by decide)
private theorem basis_17_350 : octetBasin 131072 100 2 83963 131072 3063986 4782969=true := by decide
private theorem basis_17_348 : octetBasin 131072 100 3 18427 65536 448334 1594323=true := octet_join (by decide) basis_17_349 basis_17_350
private theorem basis_17_351 : octetBasin 131072 100 3 51195 65536 415165 531441=true := by decide
private theorem basis_17_347 : octetBasin 131072 100 4 18427 32768 298889 531441=true := octet_join (by decide) basis_17_348 basis_17_351
private theorem basis_17_345 : octetBasin 131072 100 5 2043 16384 22112 177147=true := octet_join (by decide) basis_17_346 basis_17_347
private theorem basis_17_352 : octetBasin 131072 100 5 10235 16384 36895 59049=true := by decide
private theorem basis_17_344 : octetBasin 131072 100 6 2043 8192 14741 59049=true := octet_join (by decide) basis_17_345 basis_17_352
private theorem basis_17_355 : octetBasin 131072 100 4 6139 32768 33200 177147=true := by decide
private theorem basis_17_358 : octetBasin 131072 100 2 22523 131072 91331 531441=true := by decide
private theorem basis_17_359 : octetBasin 131072 100 2 88059 131072 119017 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=338924) (by decide)
  apply octet_step (z:=107239) (by decide)
  apply octet_step (z:=305383) (by decide)
  apply octet_step (z:=869629) (by decide)
  apply octet_step (z:=2476412) (by decide)
  apply octet_step (z:=2350660) (by decide)
  apply octet_step (z:=247922) (by decide)
  apply octet_step (z:=78445) (by decide)
  exact octet_done (by decide)
private theorem basis_17_357 : octetBasin 131072 100 3 22523 65536 60887 177147=true := octet_join (by decide) basis_17_358 basis_17_359
private theorem basis_17_360 : octetBasin 131072 100 3 55291 65536 49820 59049=true := by decide
private theorem basis_17_356 : octetBasin 131072 100 4 22523 32768 40591 59049=true := octet_join (by decide) basis_17_357 basis_17_360
private theorem basis_17_354 : octetBasin 131072 100 5 6139 16384 22133 59049=true := octet_join (by decide) basis_17_355 basis_17_356
private theorem basis_17_361 : octetBasin 131072 100 5 14331 16384 17219 19683=true := by decide
private theorem basis_17_353 : octetBasin 131072 100 6 6139 8192 14755 19683=true := octet_join (by decide) basis_17_354 basis_17_361
private theorem basis_17_343 : octetBasin 131072 100 7 2043 4096 9827 19683=true := octet_join (by decide) basis_17_344 basis_17_353
private theorem basis_17_363 : octetBasin 131072 100 6 4091 8192 3278 6561=true := by decide
private theorem basis_17_365 : octetBasin 131072 100 5 8187 16384 9838 19683=true := by decide
private theorem basis_17_369 : octetBasin 131072 100 2 16379 131072 199259 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=567425) (by decide)
  apply octet_step (z:=538613) (by decide)
  apply octet_step (z:=170423) (by decide)
  apply octet_step (z:=161770) (by decide)
  apply octet_step (z:=17063) (by decide)
  apply octet_step (z:=48593) (by decide)
  apply octet_step (z:=15376) (by decide)
  exact octet_done (by decide)
private theorem basis_17_370 : octetBasin 131072 100 2 81915 131072 332140 531441=true := by decide
private theorem basis_17_368 : octetBasin 131072 100 3 16379 65536 132839 531441=true := octet_join (by decide) basis_17_369 basis_17_370
private theorem basis_17_371 : octetBasin 131072 100 3 49147 65536 132853 177147=true := by decide
private theorem basis_17_367 : octetBasin 131072 100 4 16379 32768 88559 177147=true := octet_join (by decide) basis_17_368 basis_17_371
private theorem basis_17_372 : octetBasin 131072 100 4 32763 32768 59044 59049=true := by decide
private theorem basis_17_366 : octetBasin 131072 100 5 16379 16384 59039 59049=true := octet_join (by decide) basis_17_367 basis_17_372
private theorem basis_17_364 : octetBasin 131072 100 6 8187 8192 19676 19683=true := octet_join (by decide) basis_17_365 basis_17_366
private theorem basis_17_362 : octetBasin 131072 100 7 4091 4096 6556 6561=true := octet_join (by decide) basis_17_363 basis_17_364
private theorem basis_17_342 : octetBasin 131072 100 8 2043 2048 6551 6561=true := octet_join (by decide) basis_17_343 basis_17_362
private theorem basis_17_340 : octetBasin 131072 100 9 1019 1024 2180 2187=true := octet_join (by decide) basis_17_341 basis_17_342
private theorem basis_17_338 : octetBasin 131072 100 10 507 512 724 729=true := octet_join (by decide) basis_17_339 basis_17_340
private theorem basis_17_286 : octetBasin 131072 100 11 251 256 719 729=true := octet_join (by decide) basis_17_287 basis_17_338
private theorem basis_17_284 : octetBasin 131072 100 12 123 128 236 243=true := octet_join (by decide) basis_17_285 basis_17_286
private theorem basis_17_282 : octetBasin 131072 100 13 59 64 76 81=true := octet_join (by decide) basis_17_283 basis_17_284
private theorem basis_17_10 : octetBasin 131072 100 14 27 32 71 81=true := octet_join (by decide) basis_17_11 basis_17_282
private theorem basis_17_8 : octetBasin 131072 100 15 11 16 20 27=true := octet_join (by decide) basis_17_9 basis_17_10
private theorem basis_17_6 : octetBasin 131072 100 16 3 8 4 9=true := octet_join (by decide) basis_17_7 basis_17_8
private theorem basis_17_377 : octetBasin 131072 100 12 7 128 5 81=true := by decide
private theorem basis_17_386 : octetBasin 131072 100 4 71 32768 395 177147=true := by decide
private theorem basis_17_388 : octetBasin 131072 100 3 16455 65536 14828 59049=true := by decide
private theorem basis_17_390 : octetBasin 131072 100 2 49223 131072 66529 177147=true := by decide
private theorem basis_17_391 : octetBasin 131072 100 2 114759 131072 465308 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=441683) (by decide)
  apply octet_step (z:=1257767) (by decide)
  apply octet_step (z:=1193897) (by decide)
  apply octet_step (z:=10199438) (by decide)
  apply octet_step (z:=9681500) (by decide)
  apply octet_step (z:=1021096) (by decide)
  apply octet_step (z:=11966) (by decide)
  exact octet_done (by decide)
private theorem basis_17_389 : octetBasin 131072 100 3 49223 65536 133058 177147=true := octet_join (by decide) basis_17_390 basis_17_391
private theorem basis_17_387 : octetBasin 131072 100 4 16455 32768 29656 59049=true := octet_join (by decide) basis_17_388 basis_17_389
private theorem basis_17_385 : octetBasin 131072 100 5 71 16384 263 59049=true := octet_join (by decide) basis_17_386 basis_17_387
private theorem basis_17_392 : octetBasin 131072 100 5 8263 16384 9929 19683=true := by decide
private theorem basis_17_384 : octetBasin 131072 100 6 71 8192 175 19683=true := octet_join (by decide) basis_17_385 basis_17_392
private theorem basis_17_394 : octetBasin 131072 100 5 4167 16384 15025 59049=true := by decide
private theorem basis_17_397 : octetBasin 131072 100 3 12359 65536 100237 531441=true := by decide
private theorem basis_17_399 : octetBasin 131072 100 2 45127 131072 1646810 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=521063) (by decide)
  apply octet_step (z:=4451435) (by decide)
  apply octet_step (z:=4225387) (by decide)
  apply octet_step (z:=4010818) (by decide)
  apply octet_step (z:=1269049) (by decide)
  apply octet_step (z:=1204607) (by decide)
  apply octet_step (z:=10290928) (by decide)
  apply octet_step (z:=3256118) (by decide)
  apply octet_step (z:=9272312) (by decide)
  apply octet_step (z:=8801459) (by decide)
  apply octet_step (z:=928279) (by decide)
  apply octet_step (z:=293714) (by decide)
  apply octet_step (z:=836405) (by decide)
  apply octet_step (z:=29405) (by decide)
  exact octet_done (by decide)
private theorem basis_17_400 : octetBasin 131072 100 2 110663 131072 1346098 1594323=true := by decide
private theorem basis_17_398 : octetBasin 131072 100 3 45127 65536 1097873 1594323=true := octet_join (by decide) basis_17_399 basis_17_400
private theorem basis_17_396 : octetBasin 131072 100 4 12359 32768 200474 531441=true := octet_join (by decide) basis_17_397 basis_17_398
private theorem basis_17_401 : octetBasin 131072 100 4 28743 32768 155398 177147=true := by decide
private theorem basis_17_395 : octetBasin 131072 100 5 12359 16384 133649 177147=true := octet_join (by decide) basis_17_396 basis_17_401
private theorem basis_17_393 : octetBasin 131072 100 6 4167 8192 30050 59049=true := octet_join (by decide) basis_17_394 basis_17_395
private theorem basis_17_383 : octetBasin 131072 100 7 71 4096 350 19683=true := octet_join (by decide) basis_17_384 basis_17_393
private theorem basis_17_402 : octetBasin 131072 100 7 2119 4096 3397 6561=true := by decide
private theorem basis_17_382 : octetBasin 131072 100 8 71 2048 233 6561=true := octet_join (by decide) basis_17_383 basis_17_402
private theorem basis_17_403 : octetBasin 131072 100 8 1095 2048 1171 2187=true := by decide
private theorem basis_17_381 : octetBasin 131072 100 9 71 1024 155 2187=true := octet_join (by decide) basis_17_382 basis_17_403
private theorem basis_17_404 : octetBasin 131072 100 9 583 1024 416 729=true := by decide
private theorem basis_17_380 : octetBasin 131072 100 10 71 512 103 729=true := octet_join (by decide) basis_17_381 basis_17_404
private theorem basis_17_410 : octetBasin 131072 100 5 327 16384 3554 177147=true := by decide
private theorem basis_17_413 : octetBasin 131072 100 3 8519 65536 23032 177147=true := by decide
private theorem basis_17_415 : octetBasin 131072 100 2 41287 131072 502226 1594323=true := by decide
private theorem basis_17_416 : octetBasin 131072 100 2 106823 131072 433129 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1233407) (by decide)
  apply octet_step (z:=31610897) (by decide)
  apply octet_step (z:=3333962) (by decide)
  apply octet_step (z:=1054889) (by decide)
  apply octet_step (z:=9011897) (by decide)
  apply octet_step (z:=2851421) (by decide)
  apply octet_step (z:=300736) (by decide)
  apply octet_step (z:=10574) (by decide)
  exact octet_done (by decide)
private theorem basis_17_414 : octetBasin 131072 100 3 41287 65536 334817 531441=true := octet_join (by decide) basis_17_415 basis_17_416
private theorem basis_17_412 : octetBasin 131072 100 4 8519 32768 46064 177147=true := octet_join (by decide) basis_17_413 basis_17_414
private theorem basis_17_417 : octetBasin 131072 100 4 24903 32768 44879 59049=true := by decide
private theorem basis_17_411 : octetBasin 131072 100 5 8519 16384 30709 59049=true := octet_join (by decide) basis_17_412 basis_17_417
private theorem basis_17_409 : octetBasin 131072 100 6 327 8192 2369 59049=true := octet_join (by decide) basis_17_410 basis_17_411
private theorem basis_17_418 : octetBasin 131072 100 6 4423 8192 10631 19683=true := by decide
private theorem basis_17_408 : octetBasin 131072 100 7 327 4096 1579 19683=true := octet_join (by decide) basis_17_409 basis_17_418
private theorem basis_17_424 : octetBasin 131072 100 2 2375 131072 28910 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=9148) (by decide)
  apply octet_step (z:=8687) (by decide)
  apply octet_step (z:=74222) (by decide)
  apply octet_step (z:=23485) (by decide)
  apply octet_step (z:=22295) (by decide)
  apply octet_step (z:=7055) (by decide)
  apply octet_step (z:=6698) (by decide)
  apply octet_step (z:=236) (by decide)
  exact octet_done (by decide)
private theorem basis_17_425 : octetBasin 131072 100 2 67911 131072 275357 531441=true := by decide
private theorem basis_17_423 : octetBasin 131072 100 3 2375 65536 19273 531441=true := octet_join (by decide) basis_17_424 basis_17_425
private theorem basis_17_426 : octetBasin 131072 100 3 35143 65536 854981 1594323=true := by decide
private theorem basis_17_422 : octetBasin 131072 100 4 2375 32768 38546 531441=true := octet_join (by decide) basis_17_423 basis_17_426
private theorem basis_17_427 : octetBasin 131072 100 4 18759 32768 101422 177147=true := by decide
private theorem basis_17_421 : octetBasin 131072 100 5 2375 16384 25697 177147=true := octet_join (by decide) basis_17_422 basis_17_427
private theorem basis_17_429 : octetBasin 131072 100 4 10567 32768 19045 59049=true := by decide
private theorem basis_17_431 : octetBasin 131072 100 3 26951 65536 218564 531441=true := by decide
private theorem basis_17_433 : octetBasin 131072 100 2 59719 131072 80714 177147=true := by decide
private theorem basis_17_434 : octetBasin 131072 100 2 125255 131072 507863 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=482075) (by decide)
  apply octet_step (z:=4118363) (by decide)
  apply octet_step (z:=11727686) (by decide)
  apply octet_step (z:=1236905) (by decide)
  apply octet_step (z:=10566854) (by decide)
  apply octet_step (z:=371491) (by decide)
  apply octet_step (z:=39181) (by decide)
  exact octet_done (by decide)
private theorem basis_17_432 : octetBasin 131072 100 3 59719 65536 161428 177147=true := octet_join (by decide) basis_17_433 basis_17_434
private theorem basis_17_430 : octetBasin 131072 100 4 26951 32768 145709 177147=true := octet_join (by decide) basis_17_431 basis_17_432
private theorem basis_17_428 : octetBasin 131072 100 5 10567 16384 38090 59049=true := octet_join (by decide) basis_17_429 basis_17_430
private theorem basis_17_420 : octetBasin 131072 100 6 2375 8192 17131 59049=true := octet_join (by decide) basis_17_421 basis_17_428
private theorem basis_17_435 : octetBasin 131072 100 6 6471 8192 139967 177147=true := by decide
private theorem basis_17_419 : octetBasin 131072 100 7 2375 4096 34262 59049=true := octet_join (by decide) basis_17_420 basis_17_435
private theorem basis_17_407 : octetBasin 131072 100 8 327 2048 3158 19683=true := octet_join (by decide) basis_17_408 basis_17_419
private theorem basis_17_439 : octetBasin 131072 100 5 1351 16384 1625 19683=true := by decide
private theorem basis_17_441 : octetBasin 131072 100 4 9543 32768 17200 59049=true := by decide
private theorem basis_17_444 : octetBasin 131072 100 2 25927 131072 105131 531441=true := by decide
private theorem basis_17_445 : octetBasin 131072 100 2 91463 131072 123617 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=352025) (by decide)
  apply octet_step (z:=334151) (by decide)
  apply octet_step (z:=951551) (by decide)
  apply octet_step (z:=24387236) (by decide)
  apply octet_step (z:=23148827) (by decide)
  apply octet_step (z:=197759717) (by decide)
  apply octet_step (z:=62572412) (by decide)
  apply octet_step (z:=59394910) (by decide)
  apply octet_step (z:=56378764) (by decide)
  apply octet_step (z:=1982066) (by decide)
  apply octet_step (z:=627139) (by decide)
  apply octet_step (z:=595295) (by decide)
  apply octet_step (z:=565066) (by decide)
  apply octet_step (z:=178793) (by decide)
  apply octet_step (z:=169715) (by decide)
  apply octet_step (z:=161099) (by decide)
  apply octet_step (z:=16991) (by decide)
  exact octet_done (by decide)
private theorem basis_17_443 : octetBasin 131072 100 3 25927 65536 70087 177147=true := octet_join (by decide) basis_17_444 basis_17_445
private theorem basis_17_447 : octetBasin 131072 100 2 58695 131072 237991 531441=true := by decide
private theorem basis_17_448 : octetBasin 131072 100 2 124231 131072 1511135 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=4303196) (by decide)
  apply octet_step (z:=453853) (by decide)
  apply octet_step (z:=143603) (by decide)
  apply octet_step (z:=136313) (by decide)
  apply octet_step (z:=388178) (by decide)
  apply octet_step (z:=1105406) (by decide)
  apply octet_step (z:=9443465) (by decide)
  apply octet_step (z:=26891747) (by decide)
  apply octet_step (z:=945413) (by decide)
  apply octet_step (z:=99712) (by decide)
  exact octet_done (by decide)
private theorem basis_17_446 : octetBasin 131072 100 3 58695 65536 475982 531441=true := octet_join (by decide) basis_17_447 basis_17_448
private theorem basis_17_442 : octetBasin 131072 100 4 25927 32768 140174 177147=true := octet_join (by decide) basis_17_443 basis_17_446
private theorem basis_17_440 : octetBasin 131072 100 5 9543 16384 34400 59049=true := octet_join (by decide) basis_17_441 basis_17_442
private theorem basis_17_438 : octetBasin 131072 100 6 1351 8192 3250 19683=true := octet_join (by decide) basis_17_439 basis_17_440
private theorem basis_17_449 : octetBasin 131072 100 6 5447 8192 39275 59049=true := by decide
private theorem basis_17_437 : octetBasin 131072 100 7 1351 4096 6500 19683=true := octet_join (by decide) basis_17_438 basis_17_449
private theorem basis_17_450 : octetBasin 131072 100 7 3399 4096 5447 6561=true := by decide
private theorem basis_17_436 : octetBasin 131072 100 8 1351 2048 4333 6561=true := octet_join (by decide) basis_17_437 basis_17_450
private theorem basis_17_406 : octetBasin 131072 100 9 327 1024 2105 6561=true := octet_join (by decide) basis_17_407 basis_17_436
private theorem basis_17_453 : octetBasin 131072 100 7 839 4096 4040 19683=true := by decide
private theorem basis_17_458 : octetBasin 131072 100 3 2887 65536 2603 59049=true := by decide
private theorem basis_17_460 : octetBasin 131072 100 2 35655 131072 144575 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1235108) (by decide)
  apply octet_step (z:=1172393) (by decide)
  apply octet_step (z:=10015730) (by decide)
  apply octet_step (z:=9507122) (by decide)
  apply octet_step (z:=3008114) (by decide)
  apply octet_step (z:=951787) (by decide)
  apply octet_step (z:=2710367) (by decide)
  apply octet_step (z:=2572732) (by decide)
  apply octet_step (z:=2442089) (by decide)
  apply octet_step (z:=2318078) (by decide)
  apply octet_step (z:=19803284) (by decide)
  apply octet_step (z:=2088629) (by decide)
  apply octet_step (z:=220286) (by decide)
  apply octet_step (z:=627304) (by decide)
  apply octet_step (z:=22054) (by decide)
  exact octet_done (by decide)
private theorem basis_17_461 : octetBasin 131072 100 2 101191 131072 136765 177147=true := by decide
private theorem basis_17_459 : octetBasin 131072 100 3 35655 65536 96383 177147=true := octet_join (by decide) basis_17_460 basis_17_461
private theorem basis_17_457 : octetBasin 131072 100 4 2887 32768 5206 59049=true := octet_join (by decide) basis_17_458 basis_17_459
private theorem basis_17_462 : octetBasin 131072 100 4 19271 32768 104192 177147=true := by decide
private theorem basis_17_456 : octetBasin 131072 100 5 2887 16384 10412 59049=true := octet_join (by decide) basis_17_457 basis_17_462
private theorem basis_17_463 : octetBasin 131072 100 5 11079 16384 13312 19683=true := by decide
private theorem basis_17_455 : octetBasin 131072 100 6 2887 8192 6941 19683=true := octet_join (by decide) basis_17_456 basis_17_463
private theorem basis_17_464 : octetBasin 131072 100 6 6983 8192 5594 6561=true := by decide
private theorem basis_17_454 : octetBasin 131072 100 7 2887 4096 4627 6561=true := octet_join (by decide) basis_17_455 basis_17_464
private theorem basis_17_452 : octetBasin 131072 100 8 839 2048 2693 6561=true := octet_join (by decide) basis_17_453 basis_17_454
private theorem basis_17_469 : octetBasin 131072 100 4 1863 32768 3361 59049=true := by decide
private theorem basis_17_471 : octetBasin 131072 100 3 18247 65536 147986 531441=true := by decide
private theorem basis_17_473 : octetBasin 131072 100 2 51015 131072 68951 177147=true := by decide
private theorem basis_17_474 : octetBasin 131072 100 2 116551 131072 472574 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=4037201) (by decide)
  apply octet_step (z:=3832190) (by decide)
  apply octet_step (z:=10912765) (by decide)
  apply octet_step (z:=31075811) (by decide)
  apply octet_step (z:=1092509) (by decide)
  apply octet_step (z:=1037033) (by decide)
  apply octet_step (z:=2953118) (by decide)
  apply octet_step (z:=2803157) (by decide)
  apply octet_step (z:=98549) (by decide)
  exact octet_done (by decide)
private theorem basis_17_472 : octetBasin 131072 100 3 51015 65536 137902 177147=true := octet_join (by decide) basis_17_473 basis_17_474
private theorem basis_17_470 : octetBasin 131072 100 4 18247 32768 98657 177147=true := octet_join (by decide) basis_17_471 basis_17_472
private theorem basis_17_468 : octetBasin 131072 100 5 1863 16384 6722 59049=true := octet_join (by decide) basis_17_469 basis_17_470
private theorem basis_17_475 : octetBasin 131072 100 5 10055 16384 12082 19683=true := by decide
private theorem basis_17_467 : octetBasin 131072 100 6 1863 8192 4481 19683=true := octet_join (by decide) basis_17_468 basis_17_475
private theorem basis_17_476 : octetBasin 131072 100 6 5959 8192 4774 6561=true := by decide
private theorem basis_17_466 : octetBasin 131072 100 7 1863 4096 2987 6561=true := octet_join (by decide) basis_17_467 basis_17_476
private theorem basis_17_477 : octetBasin 131072 100 7 3911 4096 2089 2187=true := by decide
private theorem basis_17_465 : octetBasin 131072 100 8 1863 2048 1991 2187=true := octet_join (by decide) basis_17_466 basis_17_477
private theorem basis_17_451 : octetBasin 131072 100 9 839 1024 1795 2187=true := octet_join (by decide) basis_17_452 basis_17_465
private theorem basis_17_405 : octetBasin 131072 100 10 327 512 1403 2187=true := octet_join (by decide) basis_17_406 basis_17_451
private theorem basis_17_379 : octetBasin 131072 100 11 71 256 206 729=true := octet_join (by decide) basis_17_380 basis_17_405
private theorem basis_17_478 : octetBasin 131072 100 11 199 256 190 243=true := by decide
private theorem basis_17_378 : octetBasin 131072 100 12 71 128 137 243=true := octet_join (by decide) basis_17_379 basis_17_478
private theorem basis_17_376 : octetBasin 131072 100 13 7 64 10 81=true := octet_join (by decide) basis_17_377 basis_17_378
private theorem basis_17_481 : octetBasin 131072 100 11 39 256 38 243=true := by decide
private theorem basis_17_487 : octetBasin 131072 100 6 167 8192 3644 177147=true := by decide
private theorem basis_17_490 : octetBasin 131072 100 4 4263 32768 69164 531441=true := by decide
private theorem basis_17_492 : octetBasin 131072 100 3 20647 65536 55814 177147=true := by decide
private theorem basis_17_494 : octetBasin 131072 100 2 53415 131072 649745 1594323=true := by decide
private theorem basis_17_495 : octetBasin 131072 100 2 118951 131072 482302 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=4120307) (by decide)
  apply octet_step (z:=3911075) (by decide)
  apply octet_step (z:=1237490) (by decide)
  apply octet_step (z:=1174652) (by decide)
  apply octet_step (z:=1115005) (by decide)
  apply octet_step (z:=1058386) (by decide)
  apply octet_step (z:=3013928) (by decide)
  apply octet_step (z:=105959) (by decide)
  exact octet_done (by decide)
private theorem basis_17_493 : octetBasin 131072 100 3 53415 65536 433163 531441=true := octet_join (by decide) basis_17_494 basis_17_495
private theorem basis_17_491 : octetBasin 131072 100 4 20647 32768 111628 177147=true := octet_join (by decide) basis_17_492 basis_17_493
private theorem basis_17_489 : octetBasin 131072 100 5 4263 16384 46109 177147=true := octet_join (by decide) basis_17_490 basis_17_491
private theorem basis_17_496 : octetBasin 131072 100 5 12455 16384 44894 59049=true := by decide
private theorem basis_17_488 : octetBasin 131072 100 6 4263 8192 30739 59049=true := octet_join (by decide) basis_17_489 basis_17_496
private theorem basis_17_486 : octetBasin 131072 100 7 167 4096 2429 59049=true := octet_join (by decide) basis_17_487 basis_17_488
private theorem basis_17_500 : octetBasin 131072 100 4 2215 32768 11983 177147=true := by decide
private theorem basis_17_503 : octetBasin 131072 100 2 18599 131072 226253 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=23863) (by decide)
  apply octet_step (z:=67958) (by decide)
  apply octet_step (z:=21503) (by decide)
  apply octet_step (z:=551123) (by decide)
  apply octet_step (z:=523138) (by decide)
  apply octet_step (z:=55175) (by decide)
  apply octet_step (z:=17458) (by decide)
  exact octet_done (by decide)
private theorem basis_17_504 : octetBasin 131072 100 2 84135 131072 341138 531441=true := by decide
private theorem basis_17_502 : octetBasin 131072 100 3 18599 65536 150835 531441=true := octet_join (by decide) basis_17_503 basis_17_504
private theorem basis_17_505 : octetBasin 131072 100 3 51367 65536 1249667 1594323=true := by decide
private theorem basis_17_501 : octetBasin 131072 100 4 18599 32768 301670 531441=true := octet_join (by decide) basis_17_502 basis_17_505
private theorem basis_17_499 : octetBasin 131072 100 5 2215 16384 23966 177147=true := octet_join (by decide) basis_17_500 basis_17_501
private theorem basis_17_508 : octetBasin 131072 100 3 10407 65536 28135 177147=true := by decide
private theorem basis_17_510 : octetBasin 131072 100 2 43175 131072 175063 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=166175) (by decide)
  apply octet_step (z:=473212) (by decide)
  apply octet_step (z:=449185) (by decide)
  apply octet_step (z:=426377) (by decide)
  apply octet_step (z:=1214180) (by decide)
  apply octet_step (z:=384176) (by decide)
  apply octet_step (z:=40520) (by decide)
  exact octet_done (by decide)
private theorem basis_17_511 : octetBasin 131072 100 2 108711 131072 1322351 1594323=true := by decide
private theorem basis_17_509 : octetBasin 131072 100 3 43175 65536 350126 531441=true := octet_join (by decide) basis_17_510 basis_17_511
private theorem basis_17_507 : octetBasin 131072 100 4 10407 32768 56270 177147=true := octet_join (by decide) basis_17_508 basis_17_509
private theorem basis_17_512 : octetBasin 131072 100 4 26791 32768 48281 59049=true := by decide
private theorem basis_17_506 : octetBasin 131072 100 5 10407 16384 37513 59049=true := octet_join (by decide) basis_17_507 basis_17_512
private theorem basis_17_498 : octetBasin 131072 100 6 2215 8192 15977 59049=true := octet_join (by decide) basis_17_499 basis_17_506
private theorem basis_17_513 : octetBasin 131072 100 6 6311 8192 15167 19683=true := by decide
private theorem basis_17_497 : octetBasin 131072 100 7 2215 4096 10651 19683=true := octet_join (by decide) basis_17_498 basis_17_513
private theorem basis_17_485 : octetBasin 131072 100 8 167 2048 1619 19683=true := octet_join (by decide) basis_17_486 basis_17_497
private theorem basis_17_515 : octetBasin 131072 100 7 1191 4096 1910 6561=true := by decide
private theorem basis_17_517 : octetBasin 131072 100 6 3239 8192 7786 19683=true := by decide
private theorem basis_17_521 : octetBasin 131072 100 3 7335 65536 59494 531441=true := by decide
private theorem basis_17_523 : octetBasin 131072 100 2 40103 131072 487822 1594323=true := by decide
private theorem basis_17_524 : octetBasin 131072 100 2 105639 131072 3854951 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=32932736) (by decide)
  apply octet_step (z:=385931) (by decide)
  apply octet_step (z:=366335) (by decide)
  apply octet_step (z:=9388790) (by decide)
  apply octet_step (z:=8912018) (by decide)
  apply octet_step (z:=2819819) (by decide)
  apply octet_step (z:=8029880) (by decide)
  apply octet_step (z:=846902) (by decide)
  apply octet_step (z:=2411693) (by decide)
  apply octet_step (z:=763076) (by decide)
  apply octet_step (z:=26827) (by decide)
  exact octet_done (by decide)
private theorem basis_17_522 : octetBasin 131072 100 3 40103 65536 975644 1594323=true := octet_join (by decide) basis_17_523 basis_17_524
private theorem basis_17_520 : octetBasin 131072 100 4 7335 32768 118988 531441=true := octet_join (by decide) basis_17_521 basis_17_522
private theorem basis_17_525 : octetBasin 131072 100 4 23719 32768 128236 177147=true := by decide
private theorem basis_17_519 : octetBasin 131072 100 5 7335 16384 79325 177147=true := octet_join (by decide) basis_17_520 basis_17_525
private theorem basis_17_526 : octetBasin 131072 100 5 15527 16384 55966 59049=true := by decide
private theorem basis_17_518 : octetBasin 131072 100 6 7335 8192 52883 59049=true := octet_join (by decide) basis_17_519 basis_17_526
private theorem basis_17_516 : octetBasin 131072 100 7 3239 4096 15572 19683=true := octet_join (by decide) basis_17_517 basis_17_518
private theorem basis_17_514 : octetBasin 131072 100 8 1191 2048 3820 6561=true := octet_join (by decide) basis_17_515 basis_17_516
private theorem basis_17_484 : octetBasin 131072 100 9 167 1024 1079 6561=true := octet_join (by decide) basis_17_485 basis_17_514
private theorem basis_17_529 : octetBasin 131072 100 7 679 4096 1090 6561=true := by decide
private theorem basis_17_532 : octetBasin 131072 100 5 2727 16384 3278 19683=true := by decide
private theorem basis_17_536 : octetBasin 131072 100 2 10919 131072 132839 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=378283) (by decide)
  apply octet_step (z:=359075) (by decide)
  apply octet_step (z:=113615) (by decide)
  apply octet_step (z:=323540) (by decide)
  apply octet_step (z:=11375) (by decide)
  apply octet_step (z:=32395) (by decide)
  apply octet_step (z:=30752) (by decide)
  apply octet_step (z:=1082) (by decide)
  exact octet_done (by decide)
private theorem basis_17_537 : octetBasin 131072 100 2 76455 131072 310000 531441=true := by decide
private theorem basis_17_535 : octetBasin 131072 100 3 10919 65536 88559 531441=true := octet_join (by decide) basis_17_536 basis_17_537
private theorem basis_17_538 : octetBasin 131072 100 3 43687 65536 118093 177147=true := by decide
private theorem basis_17_534 : octetBasin 131072 100 4 10919 32768 59039 177147=true := octet_join (by decide) basis_17_535 basis_17_538
private theorem basis_17_539 : octetBasin 131072 100 4 27303 32768 49204 59049=true := by decide
private theorem basis_17_533 : octetBasin 131072 100 5 10919 16384 39359 59049=true := octet_join (by decide) basis_17_534 basis_17_539
private theorem basis_17_531 : octetBasin 131072 100 6 2727 8192 6556 19683=true := octet_join (by decide) basis_17_532 basis_17_533
private theorem basis_17_542 : octetBasin 131072 100 4 6823 32768 36895 177147=true := by decide
private theorem basis_17_544 : octetBasin 131072 100 3 23207 65536 188203 531441=true := by decide
private theorem basis_17_546 : octetBasin 131072 100 2 55975 131072 2042657 4782969=true := by decide
private theorem basis_17_547 : octetBasin 131072 100 2 121511 131072 1478047 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=12626918) (by decide)
  apply octet_step (z:=3995237) (by decide)
  apply octet_step (z:=421373) (by decide)
  apply octet_step (z:=1199933) (by decide)
  apply octet_step (z:=379667) (by decide)
  apply octet_step (z:=360389) (by decide)
  apply octet_step (z:=12670) (by decide)
  exact octet_done (by decide)
private theorem basis_17_545 : octetBasin 131072 100 3 55975 65536 1361771 1594323=true := octet_join (by decide) basis_17_546 basis_17_547
private theorem basis_17_543 : octetBasin 131072 100 4 23207 32768 376406 531441=true := octet_join (by decide) basis_17_544 basis_17_545
private theorem basis_17_541 : octetBasin 131072 100 5 6823 16384 73790 177147=true := octet_join (by decide) basis_17_542 basis_17_543
private theorem basis_17_548 : octetBasin 131072 100 5 15015 16384 54121 59049=true := by decide
private theorem basis_17_540 : octetBasin 131072 100 6 6823 8192 49193 59049=true := octet_join (by decide) basis_17_541 basis_17_548
private theorem basis_17_530 : octetBasin 131072 100 7 2727 4096 13112 19683=true := octet_join (by decide) basis_17_531 basis_17_540
private theorem basis_17_528 : octetBasin 131072 100 8 679 2048 2180 6561=true := octet_join (by decide) basis_17_529 basis_17_530
private theorem basis_17_549 : octetBasin 131072 100 8 1703 2048 1820 2187=true := by decide
private theorem basis_17_527 : octetBasin 131072 100 9 679 1024 1453 2187=true := octet_join (by decide) basis_17_528 basis_17_549
private theorem basis_17_483 : octetBasin 131072 100 10 167 512 719 2187=true := octet_join (by decide) basis_17_484 basis_17_527
private theorem basis_17_551 : octetBasin 131072 100 9 423 1024 302 729=true := by decide
private theorem basis_17_553 : octetBasin 131072 100 8 935 2048 1000 2187=true := by decide
private theorem basis_17_556 : octetBasin 131072 100 6 1959 8192 4711 19683=true := by decide
private theorem basis_17_558 : octetBasin 131072 100 5 6055 16384 21829 59049=true := by decide
private theorem basis_17_561 : octetBasin 131072 100 3 14247 65536 115546 531441=true := by decide
private theorem basis_17_563 : octetBasin 131072 100 2 47015 131072 571900 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1628585) (by decide)
  apply octet_step (z:=13912964) (by decide)
  apply octet_step (z:=4402151) (by decide)
  apply octet_step (z:=12535816) (by decide)
  apply octet_step (z:=1322138) (by decide)
  apply octet_step (z:=139445) (by decide)
  apply octet_step (z:=14708) (by decide)
  exact octet_done (by decide)
private theorem basis_17_564 : octetBasin 131072 100 2 112551 131072 4107185 4782969=true := by decide
private theorem basis_17_562 : octetBasin 131072 100 3 47015 65536 1143800 1594323=true := octet_join (by decide) basis_17_563 basis_17_564
private theorem basis_17_560 : octetBasin 131072 100 4 14247 32768 231092 531441=true := octet_join (by decide) basis_17_561 basis_17_562
private theorem basis_17_565 : octetBasin 131072 100 4 30631 32768 165604 177147=true := by decide
private theorem basis_17_559 : octetBasin 131072 100 5 14247 16384 154061 177147=true := octet_join (by decide) basis_17_560 basis_17_565
private theorem basis_17_557 : octetBasin 131072 100 6 6055 8192 43658 59049=true := octet_join (by decide) basis_17_558 basis_17_559
private theorem basis_17_555 : octetBasin 131072 100 7 1959 4096 9422 19683=true := octet_join (by decide) basis_17_556 basis_17_557
private theorem basis_17_566 : octetBasin 131072 100 7 4007 4096 6421 6561=true := by decide
private theorem basis_17_554 : octetBasin 131072 100 8 1959 2048 6281 6561=true := octet_join (by decide) basis_17_555 basis_17_566
private theorem basis_17_552 : octetBasin 131072 100 9 935 1024 2000 2187=true := octet_join (by decide) basis_17_553 basis_17_554
private theorem basis_17_550 : octetBasin 131072 100 10 423 512 604 729=true := octet_join (by decide) basis_17_551 basis_17_552
private theorem basis_17_482 : octetBasin 131072 100 11 167 256 479 729=true := octet_join (by decide) basis_17_483 basis_17_550
private theorem basis_17_480 : octetBasin 131072 100 12 39 128 76 243=true := octet_join (by decide) basis_17_481 basis_17_482
private theorem basis_17_571 : octetBasin 131072 100 8 103 2048 334 6561=true := by decide
private theorem basis_17_573 : octetBasin 131072 100 7 1127 4096 5422 19683=true := by decide
private theorem basis_17_575 : octetBasin 131072 100 6 3175 8192 68687 177147=true := by decide
private theorem basis_17_577 : octetBasin 131072 100 5 7271 16384 26210 59049=true := by decide
private theorem basis_17_579 : octetBasin 131072 100 4 15463 32768 83602 177147=true := by decide
private theorem basis_17_582 : octetBasin 131072 100 2 31847 131072 1162187 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=367724) (by decide)
  apply octet_step (z:=349055) (by decide)
  apply octet_step (z:=2981974) (by decide)
  apply octet_step (z:=943516) (by decide)
  apply octet_step (z:=895607) (by decide)
  apply octet_step (z:=283376) (by decide)
  apply octet_step (z:=89666) (by decide)
  apply octet_step (z:=28372) (by decide)
  exact octet_done (by decide)
private theorem basis_17_583 : octetBasin 131072 100 2 97383 131072 1184557 1594323=true := by decide
private theorem basis_17_581 : octetBasin 131072 100 3 31847 65536 774791 1594323=true := octet_join (by decide) basis_17_582 basis_17_583
private theorem basis_17_584 : octetBasin 131072 100 3 64615 65536 523984 531441=true := by decide
private theorem basis_17_580 : octetBasin 131072 100 4 31847 32768 516527 531441=true := octet_join (by decide) basis_17_581 basis_17_584
private theorem basis_17_578 : octetBasin 131072 100 5 15463 16384 167204 177147=true := octet_join (by decide) basis_17_579 basis_17_580
private theorem basis_17_576 : octetBasin 131072 100 6 7271 8192 52420 59049=true := octet_join (by decide) basis_17_577 basis_17_578
private theorem basis_17_574 : octetBasin 131072 100 7 3175 4096 45791 59049=true := octet_join (by decide) basis_17_575 basis_17_576
private theorem basis_17_572 : octetBasin 131072 100 8 1127 2048 10844 19683=true := octet_join (by decide) basis_17_573 basis_17_574
private theorem basis_17_570 : octetBasin 131072 100 9 103 1024 668 6561=true := octet_join (by decide) basis_17_571 basis_17_572
private theorem basis_17_586 : octetBasin 131072 100 8 615 2048 658 2187=true := by decide
private theorem basis_17_587 : octetBasin 131072 100 8 1639 2048 5255 6561=true := by decide
private theorem basis_17_585 : octetBasin 131072 100 9 615 1024 1316 2187=true := octet_join (by decide) basis_17_586 basis_17_587
private theorem basis_17_569 : octetBasin 131072 100 10 103 512 445 2187=true := octet_join (by decide) basis_17_570 basis_17_585
private theorem basis_17_591 : octetBasin 131072 100 7 359 4096 577 6561=true := by decide
private theorem basis_17_596 : octetBasin 131072 100 3 2407 65536 2170 59049=true := by decide
private theorem basis_17_598 : octetBasin 131072 100 2 35175 131072 47542 177147=true := by decide
private theorem basis_17_599 : octetBasin 131072 100 2 100711 131072 408347 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=3488507) (by decide)
  apply octet_step (z:=9934073) (by decide)
  apply octet_step (z:=9429610) (by decide)
  apply octet_step (z:=331510) (by decide)
  apply octet_step (z:=314678) (by decide)
  apply octet_step (z:=896102) (by decide)
  apply octet_step (z:=94511) (by decide)
  exact octet_done (by decide)
private theorem basis_17_597 : octetBasin 131072 100 3 35175 65536 95084 177147=true := octet_join (by decide) basis_17_598 basis_17_599
private theorem basis_17_595 : octetBasin 131072 100 4 2407 32768 4340 59049=true := octet_join (by decide) basis_17_596 basis_17_597
private theorem basis_17_600 : octetBasin 131072 100 4 18791 32768 101594 177147=true := by decide
private theorem basis_17_594 : octetBasin 131072 100 5 2407 16384 8680 59049=true := octet_join (by decide) basis_17_595 basis_17_600
private theorem basis_17_601 : octetBasin 131072 100 5 10599 16384 114614 177147=true := by decide
private theorem basis_17_593 : octetBasin 131072 100 6 2407 8192 17360 59049=true := octet_join (by decide) basis_17_594 basis_17_601
private theorem basis_17_603 : octetBasin 131072 100 5 6503 16384 7814 19683=true := by decide
private theorem basis_17_607 : octetBasin 131072 100 2 14695 131072 178766 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=169690) (by decide)
  apply octet_step (z:=53693) (by decide)
  apply octet_step (z:=50969) (by decide)
  apply octet_step (z:=48383) (by decide)
  apply octet_step (z:=1240028) (by decide)
  apply octet_step (z:=392354) (by decide)
  apply octet_step (z:=124145) (by decide)
  apply octet_step (z:=13094) (by decide)
  exact octet_done (by decide)
private theorem basis_17_608 : octetBasin 131072 100 2 80231 131072 325309 531441=true := by decide
private theorem basis_17_606 : octetBasin 131072 100 3 14695 65536 119177 531441=true := octet_join (by decide) basis_17_607 basis_17_608
private theorem basis_17_609 : octetBasin 131072 100 3 47463 65536 128299 177147=true := by decide
private theorem basis_17_605 : octetBasin 131072 100 4 14695 32768 79451 177147=true := octet_join (by decide) basis_17_606 basis_17_609
private theorem basis_17_610 : octetBasin 131072 100 4 31079 32768 56008 59049=true := by decide
private theorem basis_17_604 : octetBasin 131072 100 5 14695 16384 52967 59049=true := octet_join (by decide) basis_17_605 basis_17_610
private theorem basis_17_602 : octetBasin 131072 100 6 6503 8192 15628 19683=true := octet_join (by decide) basis_17_603 basis_17_604
private theorem basis_17_592 : octetBasin 131072 100 7 2407 4096 11573 19683=true := octet_join (by decide) basis_17_593 basis_17_602
private theorem basis_17_590 : octetBasin 131072 100 8 359 2048 1154 6561=true := octet_join (by decide) basis_17_591 basis_17_592
private theorem basis_17_614 : octetBasin 131072 100 5 1383 16384 1663 19683=true := by decide
private theorem basis_17_618 : octetBasin 131072 100 2 9575 131072 12943 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=12287) (by decide)
  apply octet_step (z:=314927) (by decide)
  apply octet_step (z:=896807) (by decide)
  apply octet_step (z:=851267) (by decide)
  apply octet_step (z:=269347) (by decide)
  apply octet_step (z:=28408) (by decide)
  apply octet_step (z:=26972) (by decide)
  apply octet_step (z:=2845) (by decide)
  exact octet_done (by decide)
private theorem basis_17_619 : octetBasin 131072 100 2 75111 131072 304550 531441=true := by decide
private theorem basis_17_617 : octetBasin 131072 100 3 9575 65536 25886 177147=true := octet_join (by decide) basis_17_618 basis_17_619
private theorem basis_17_620 : octetBasin 131072 100 3 42343 65536 38153 59049=true := by decide
private theorem basis_17_616 : octetBasin 131072 100 4 9575 32768 17257 59049=true := octet_join (by decide) basis_17_617 basis_17_620
private theorem basis_17_621 : octetBasin 131072 100 4 25959 32768 140345 177147=true := by decide
private theorem basis_17_615 : octetBasin 131072 100 5 9575 16384 34514 59049=true := octet_join (by decide) basis_17_616 basis_17_621
private theorem basis_17_613 : octetBasin 131072 100 6 1383 8192 3326 19683=true := octet_join (by decide) basis_17_614 basis_17_615
private theorem basis_17_622 : octetBasin 131072 100 6 5479 8192 39503 59049=true := by decide
private theorem basis_17_612 : octetBasin 131072 100 7 1383 4096 6652 19683=true := octet_join (by decide) basis_17_613 basis_17_622
private theorem basis_17_624 : octetBasin 131072 100 6 3431 8192 74222 177147=true := by decide
private theorem basis_17_629 : octetBasin 131072 100 2 7527 131072 91574 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=86926) (by decide)
  apply octet_step (z:=82514) (by decide)
  apply octet_step (z:=234980) (by decide)
  apply octet_step (z:=74351) (by decide)
  apply octet_step (z:=211729) (by decide)
  apply octet_step (z:=22331) (by decide)
  apply octet_step (z:=7066) (by decide)
  exact octet_done (by decide)
private theorem basis_17_630 : octetBasin 131072 100 2 73063 131072 296245 531441=true := by decide
private theorem basis_17_628 : octetBasin 131072 100 3 7527 65536 61049 531441=true := octet_join (by decide) basis_17_629 basis_17_630
private theorem basis_17_631 : octetBasin 131072 100 3 40295 65536 108923 177147=true := by decide
private theorem basis_17_627 : octetBasin 131072 100 4 7527 32768 40699 177147=true := octet_join (by decide) basis_17_628 basis_17_631
private theorem basis_17_632 : octetBasin 131072 100 4 23911 32768 387818 531441=true := by decide
private theorem basis_17_626 : octetBasin 131072 100 5 7527 16384 81398 177147=true := octet_join (by decide) basis_17_627 basis_17_632
private theorem basis_17_633 : octetBasin 131072 100 5 15719 16384 56657 59049=true := by decide
private theorem basis_17_625 : octetBasin 131072 100 6 7527 8192 54265 59049=true := octet_join (by decide) basis_17_626 basis_17_633
private theorem basis_17_623 : octetBasin 131072 100 7 3431 4096 49481 59049=true := octet_join (by decide) basis_17_624 basis_17_625
private theorem basis_17_611 : octetBasin 131072 100 8 1383 2048 13304 19683=true := octet_join (by decide) basis_17_612 basis_17_623
private theorem basis_17_589 : octetBasin 131072 100 9 359 1024 2308 6561=true := octet_join (by decide) basis_17_590 basis_17_611
private theorem basis_17_639 : octetBasin 131072 100 4 871 32768 42443 1594323=true := by decide
private theorem basis_17_641 : octetBasin 131072 100 3 17255 65536 139934 531441=true := by decide
private theorem basis_17_643 : octetBasin 131072 100 2 50023 131072 608482 1594323=true := by decide
private theorem basis_17_644 : octetBasin 131072 100 2 115559 131072 4216931 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=444755) (by decide)
  apply octet_step (z:=1266515) (by decide)
  apply octet_step (z:=3606605) (by decide)
  apply octet_step (z:=1141154) (by decide)
  apply octet_step (z:=361070) (by decide)
  apply octet_step (z:=342737) (by decide)
  apply octet_step (z:=108445) (by decide)
  exact octet_done (by decide)
private theorem basis_17_642 : octetBasin 131072 100 3 50023 65536 1216964 1594323=true := octet_join (by decide) basis_17_643 basis_17_644
private theorem basis_17_640 : octetBasin 131072 100 4 17255 32768 279868 531441=true := octet_join (by decide) basis_17_641 basis_17_642
private theorem basis_17_638 : octetBasin 131072 100 5 871 16384 28295 531441=true := octet_join (by decide) basis_17_639 basis_17_640
private theorem basis_17_645 : octetBasin 131072 100 5 9063 16384 98005 177147=true := by decide
private theorem basis_17_637 : octetBasin 131072 100 6 871 8192 18863 177147=true := octet_join (by decide) basis_17_638 basis_17_645
private theorem basis_17_648 : octetBasin 131072 100 4 4967 32768 8953 59049=true := by decide
private theorem basis_17_651 : octetBasin 131072 100 2 21351 131072 86575 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=246539) (by decide)
  apply octet_step (z:=78007) (by decide)
  apply octet_step (z:=74047) (by decide)
  apply octet_step (z:=210863) (by decide)
  apply octet_step (z:=200156) (by decide)
  apply octet_step (z:=63332) (by decide)
  apply octet_step (z:=6680) (by decide)
  exact octet_done (by decide)
private theorem basis_17_652 : octetBasin 131072 100 2 86887 131072 1056887 1594323=true := by decide
private theorem basis_17_650 : octetBasin 131072 100 3 21351 65536 173150 531441=true := octet_join (by decide) basis_17_651 basis_17_652
private theorem basis_17_653 : octetBasin 131072 100 3 54119 65536 146290 177147=true := by decide
private theorem basis_17_649 : octetBasin 131072 100 4 21351 32768 115433 177147=true := octet_join (by decide) basis_17_650 basis_17_653
private theorem basis_17_647 : octetBasin 131072 100 5 4967 16384 17906 59049=true := octet_join (by decide) basis_17_648 basis_17_649
private theorem basis_17_654 : octetBasin 131072 100 5 13159 16384 142292 177147=true := by decide
private theorem basis_17_646 : octetBasin 131072 100 6 4967 8192 35812 59049=true := octet_join (by decide) basis_17_647 basis_17_654
private theorem basis_17_636 : octetBasin 131072 100 7 871 4096 12575 59049=true := octet_join (by decide) basis_17_637 basis_17_646
private theorem basis_17_660 : octetBasin 131072 100 2 2919 131072 3947 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=3748) (by decide)
  apply octet_step (z:=3563) (by decide)
  apply octet_step (z:=10151) (by decide)
  apply octet_step (z:=28910) (by decide)
  apply octet_step (z:=9148) (by decide)
  apply octet_step (z:=8687) (by decide)
  apply octet_step (z:=74222) (by decide)
  apply octet_step (z:=23485) (by decide)
  apply octet_step (z:=22295) (by decide)
  apply octet_step (z:=7055) (by decide)
  apply octet_step (z:=6698) (by decide)
  apply octet_step (z:=236) (by decide)
  exact octet_done (by decide)
private theorem basis_17_661 : octetBasin 131072 100 2 68455 131072 277562 531441=true := by decide
private theorem basis_17_659 : octetBasin 131072 100 3 2919 65536 7894 177147=true := octet_join (by decide) basis_17_660 basis_17_661
private theorem basis_17_662 : octetBasin 131072 100 3 35687 65536 289403 531441=true := by decide
private theorem basis_17_658 : octetBasin 131072 100 4 2919 32768 15788 177147=true := octet_join (by decide) basis_17_659 basis_17_662
private theorem basis_17_663 : octetBasin 131072 100 4 19303 32768 34787 59049=true := by decide
private theorem basis_17_657 : octetBasin 131072 100 5 2919 16384 10525 59049=true := octet_join (by decide) basis_17_658 basis_17_663
private theorem basis_17_664 : octetBasin 131072 100 5 11111 16384 120149 177147=true := by decide
private theorem basis_17_656 : octetBasin 131072 100 6 2919 8192 21050 59049=true := octet_join (by decide) basis_17_657 basis_17_664
private theorem basis_17_665 : octetBasin 131072 100 6 7015 8192 16858 19683=true := by decide
private theorem basis_17_655 : octetBasin 131072 100 7 2919 4096 14033 19683=true := octet_join (by decide) basis_17_656 basis_17_665
private theorem basis_17_635 : octetBasin 131072 100 8 871 2048 8383 19683=true := octet_join (by decide) basis_17_636 basis_17_655
private theorem basis_17_670 : octetBasin 131072 100 4 1895 32768 30755 531441=true := by decide
private theorem basis_17_673 : octetBasin 131072 100 2 18279 131072 74119 531441=true := by decide
private theorem basis_17_674 : octetBasin 131072 100 2 83815 131072 1019519 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=8709727) (by decide)
  apply octet_step (z:=8267437) (by decide)
  apply octet_step (z:=2615870) (by decide)
  apply octet_step (z:=7449104) (by decide)
  apply octet_step (z:=261883) (by decide)
  apply octet_step (z:=745757) (by decide)
  apply octet_step (z:=235963) (by decide)
  apply octet_step (z:=223982) (by decide)
  apply octet_step (z:=70870) (by decide)
  exact octet_done (by decide)
private theorem basis_17_672 : octetBasin 131072 100 3 18279 65536 148238 531441=true := octet_join (by decide) basis_17_673 basis_17_674
private theorem basis_17_675 : octetBasin 131072 100 3 51047 65536 137986 177147=true := by decide
private theorem basis_17_671 : octetBasin 131072 100 4 18279 32768 98825 177147=true := octet_join (by decide) basis_17_672 basis_17_675
private theorem basis_17_669 : octetBasin 131072 100 5 1895 16384 20503 177147=true := octet_join (by decide) basis_17_670 basis_17_671
private theorem basis_17_679 : octetBasin 131072 100 2 10087 131072 368135 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=349442) (by decide)
  apply octet_step (z:=110567) (by decide)
  apply octet_step (z:=314860) (by decide)
  apply octet_step (z:=99625) (by decide)
  apply octet_step (z:=283702) (by decide)
  apply octet_step (z:=807893) (by decide)
  apply octet_step (z:=28403) (by decide)
  apply octet_step (z:=26963) (by decide)
  apply octet_step (z:=76787) (by decide)
  apply octet_step (z:=72890) (by decide)
  apply octet_step (z:=7688) (by decide)
  exact octet_done (by decide)
private theorem basis_17_680 : octetBasin 131072 100 2 75623 131072 919873 1594323=true := by decide
private theorem basis_17_678 : octetBasin 131072 100 3 10087 65536 245423 1594323=true := octet_join (by decide) basis_17_679 basis_17_680
private theorem basis_17_681 : octetBasin 131072 100 3 42855 65536 347528 531441=true := by decide
private theorem basis_17_677 : octetBasin 131072 100 4 10087 32768 163615 531441=true := octet_join (by decide) basis_17_678 basis_17_681
private theorem basis_17_684 : octetBasin 131072 100 2 26471 131072 2898017 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=2750854) (by decide)
  apply octet_step (z:=870389) (by decide)
  apply octet_step (z:=275399) (by decide)
  apply octet_step (z:=261415) (by decide)
  apply octet_step (z:=248141) (by decide)
  apply octet_step (z:=78515) (by decide)
  apply octet_step (z:=8281) (by decide)
  exact octet_done (by decide)
private theorem basis_17_685 : octetBasin 131072 100 2 92007 131072 3357490 4782969=true := by decide
private theorem basis_17_683 : octetBasin 131072 100 3 26471 65536 1932011 4782969=true := octet_join (by decide) basis_17_684 basis_17_685
private theorem basis_17_686 : octetBasin 131072 100 3 59239 65536 1441165 1594323=true := by decide
private theorem basis_17_682 : octetBasin 131072 100 4 26471 32768 1288007 1594323=true := octet_join (by decide) basis_17_683 basis_17_686
private theorem basis_17_676 : octetBasin 131072 100 5 10087 16384 327230 531441=true := octet_join (by decide) basis_17_677 basis_17_682
private theorem basis_17_668 : octetBasin 131072 100 6 1895 8192 41006 177147=true := octet_join (by decide) basis_17_669 basis_17_676
private theorem basis_17_690 : octetBasin 131072 100 3 5991 65536 48593 531441=true := by decide
private theorem basis_17_692 : octetBasin 131072 100 2 38759 131072 157157 531441=true := by decide
private theorem basis_17_693 : octetBasin 131072 100 2 104295 131072 140959 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1204217) (by decide)
  apply octet_step (z:=1143067) (by decide)
  apply octet_step (z:=9765197) (by decide)
  apply octet_step (z:=3089771) (by decide)
  apply octet_step (z:=2932870) (by decide)
  apply octet_step (z:=927980) (by decide)
  apply octet_step (z:=293620) (by decide)
  apply octet_step (z:=92906) (by decide)
  exact octet_done (by decide)
private theorem basis_17_691 : octetBasin 131072 100 3 38759 65536 104771 177147=true := octet_join (by decide) basis_17_692 basis_17_693
private theorem basis_17_689 : octetBasin 131072 100 4 5991 32768 32395 177147=true := octet_join (by decide) basis_17_690 basis_17_691
private theorem basis_17_694 : octetBasin 131072 100 4 22375 32768 362906 531441=true := by decide
private theorem basis_17_688 : octetBasin 131072 100 5 5991 16384 64790 177147=true := octet_join (by decide) basis_17_689 basis_17_694
private theorem basis_17_695 : octetBasin 131072 100 5 14183 16384 51121 59049=true := by decide
private theorem basis_17_687 : octetBasin 131072 100 6 5991 8192 43193 59049=true := octet_join (by decide) basis_17_688 basis_17_695
private theorem basis_17_667 : octetBasin 131072 100 7 1895 4096 27337 59049=true := octet_join (by decide) basis_17_668 basis_17_687
private theorem basis_17_698 : octetBasin 131072 100 5 3943 16384 127939 531441=true := by decide
private theorem basis_17_702 : octetBasin 131072 100 2 12135 131072 1328602 14348907=true := by decide
private theorem basis_17_703 : octetBasin 131072 100 2 77671 131072 25509167 43046721=true := by
  apply octet_single (by decide)
  apply octet_step (z:=72641342) (by decide)
  apply octet_step (z:=206857577) (by decide)
  apply octet_step (z:=196353092) (by decide)
  apply octet_step (z:=20709116) (by decide)
  apply octet_step (z:=58972454) (by decide)
  apply octet_step (z:=18659254) (by decide)
  apply octet_step (z:=17711716) (by decide)
  apply octet_step (z:=1868033) (by decide)
  apply octet_step (z:=591058) (by decide)
  apply octet_step (z:=561046) (by decide)
  apply octet_step (z:=59173) (by decide)
  exact octet_done (by decide)
private theorem basis_17_701 : octetBasin 131072 100 3 12135 65536 2657204 14348907=true := octet_join (by decide) basis_17_702 basis_17_703
private theorem basis_17_704 : octetBasin 131072 100 3 44903 65536 3277219 4782969=true := by decide
private theorem basis_17_700 : octetBasin 131072 100 4 12135 32768 1771469 4782969=true := octet_join (by decide) basis_17_701 basis_17_704
private theorem basis_17_705 : octetBasin 131072 100 4 28519 32768 1387651 1594323=true := by decide
private theorem basis_17_699 : octetBasin 131072 100 5 12135 16384 1180979 1594323=true := octet_join (by decide) basis_17_700 basis_17_705
private theorem basis_17_697 : octetBasin 131072 100 6 3943 8192 255878 531441=true := octet_join (by decide) basis_17_698 basis_17_699
private theorem basis_17_710 : octetBasin 131072 100 2 8039 131072 32600 531441=true := by decide
private theorem basis_17_711 : octetBasin 131072 100 2 73575 131072 894962 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=849518) (by decide)
  apply octet_step (z:=806381) (by decide)
  apply octet_step (z:=255145) (by decide)
  apply octet_step (z:=2179709) (by decide)
  apply octet_step (z:=2069023) (by decide)
  apply octet_step (z:=5891869) (by decide)
  apply octet_step (z:=1864225) (by decide)
  apply octet_step (z:=589853) (by decide)
  apply octet_step (z:=186634) (by decide)
  apply octet_step (z:=19685) (by decide)
  exact octet_done (by decide)
private theorem basis_17_709 : octetBasin 131072 100 3 8039 65536 65200 531441=true := octet_join (by decide) basis_17_710 basis_17_711
private theorem basis_17_712 : octetBasin 131072 100 3 40807 65536 992762 1594323=true := by decide
private theorem basis_17_708 : octetBasin 131072 100 4 8039 32768 130400 531441=true := octet_join (by decide) basis_17_709 basis_17_712
private theorem basis_17_713 : octetBasin 131072 100 4 24423 32768 132040 177147=true := by decide
private theorem basis_17_707 : octetBasin 131072 100 5 8039 16384 86933 177147=true := octet_join (by decide) basis_17_708 basis_17_713
private theorem basis_17_717 : octetBasin 131072 100 2 16231 131072 65815 531441=true := by decide
private theorem basis_17_718 : octetBasin 131072 100 2 81767 131072 994607 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=2832302) (by decide)
  apply octet_step (z:=896159) (by decide)
  apply octet_step (z:=7655867) (by decide)
  apply octet_step (z:=7267094) (by decide)
  apply octet_step (z:=2299355) (by decide)
  apply octet_step (z:=2182592) (by decide)
  apply octet_step (z:=76733) (by decide)
  exact octet_done (by decide)
private theorem basis_17_716 : octetBasin 131072 100 3 16231 65536 131630 531441=true := octet_join (by decide) basis_17_717 basis_17_718
private theorem basis_17_720 : octetBasin 131072 100 2 48999 131072 596026 1594323=true := by decide
private theorem basis_17_721 : octetBasin 131072 100 2 114535 131072 4179563 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=3967321) (by decide)
  apply octet_step (z:=1255286) (by decide)
  apply octet_step (z:=397181) (by decide)
  apply octet_step (z:=377014) (by decide)
  apply octet_step (z:=357871) (by decide)
  apply octet_step (z:=3057290) (by decide)
  apply octet_step (z:=107483) (by decide)
  exact octet_done (by decide)
private theorem basis_17_719 : octetBasin 131072 100 3 48999 65536 1192052 1594323=true := octet_join (by decide) basis_17_720 basis_17_721
private theorem basis_17_715 : octetBasin 131072 100 4 16231 32768 263260 531441=true := octet_join (by decide) basis_17_716 basis_17_719
private theorem basis_17_722 : octetBasin 131072 100 4 32615 32768 1586942 1594323=true := by decide
private theorem basis_17_714 : octetBasin 131072 100 5 16231 16384 526520 531441=true := octet_join (by decide) basis_17_715 basis_17_722
private theorem basis_17_706 : octetBasin 131072 100 6 8039 8192 173866 177147=true := octet_join (by decide) basis_17_707 basis_17_714
private theorem basis_17_696 : octetBasin 131072 100 7 3943 4096 170585 177147=true := octet_join (by decide) basis_17_697 basis_17_706
private theorem basis_17_666 : octetBasin 131072 100 8 1895 2048 54674 59049=true := octet_join (by decide) basis_17_667 basis_17_696
private theorem basis_17_634 : octetBasin 131072 100 9 871 1024 16766 19683=true := octet_join (by decide) basis_17_635 basis_17_666
private theorem basis_17_588 : octetBasin 131072 100 10 359 512 4616 6561=true := octet_join (by decide) basis_17_589 basis_17_634
private theorem basis_17_568 : octetBasin 131072 100 11 103 256 890 2187=true := octet_join (by decide) basis_17_569 basis_17_588
private theorem basis_17_726 : octetBasin 131072 100 8 231 2048 248 2187=true := by decide
private theorem basis_17_729 : octetBasin 131072 100 6 1255 8192 3019 19683=true := by decide
private theorem basis_17_731 : octetBasin 131072 100 5 5351 16384 19291 59049=true := by decide
private theorem basis_17_733 : octetBasin 131072 100 4 13543 32768 219671 531441=true := by decide
private theorem basis_17_736 : octetBasin 131072 100 2 29927 131072 121348 531441=true := by decide
private theorem basis_17_737 : octetBasin 131072 100 2 95463 131072 1161206 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1102241) (by decide)
  apply octet_step (z:=1046270) (by decide)
  apply octet_step (z:=8938268) (by decide)
  apply octet_step (z:=2828125) (by decide)
  apply octet_step (z:=298279) (by decide)
  apply octet_step (z:=283133) (by decide)
  apply octet_step (z:=806273) (by decide)
  apply octet_step (z:=765332) (by decide)
  apply octet_step (z:=80720) (by decide)
  exact octet_done (by decide)
private theorem basis_17_735 : octetBasin 131072 100 3 29927 65536 242696 531441=true := octet_join (by decide) basis_17_736 basis_17_737
private theorem basis_17_738 : octetBasin 131072 100 3 62695 65536 169472 177147=true := by decide
private theorem basis_17_734 : octetBasin 131072 100 4 29927 32768 161797 177147=true := octet_join (by decide) basis_17_735 basis_17_738
private theorem basis_17_732 : octetBasin 131072 100 5 13543 16384 146447 177147=true := octet_join (by decide) basis_17_733 basis_17_734
private theorem basis_17_730 : octetBasin 131072 100 6 5351 8192 38582 59049=true := octet_join (by decide) basis_17_731 basis_17_732
private theorem basis_17_728 : octetBasin 131072 100 7 1255 4096 6038 19683=true := octet_join (by decide) basis_17_729 basis_17_730
private theorem basis_17_741 : octetBasin 131072 100 5 3303 16384 3970 19683=true := by decide
private theorem basis_17_745 : octetBasin 131072 100 2 11495 131072 46615 531441=true := by decide
private theorem basis_17_746 : octetBasin 131072 100 2 77031 131072 937007 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=2668277) (by decide)
  apply octet_step (z:=844262) (by decide)
  apply octet_step (z:=267131) (by decide)
  apply octet_step (z:=253567) (by decide)
  apply octet_step (z:=2166223) (by decide)
  apply octet_step (z:=6168662) (by decide)
  apply octet_step (z:=1951804) (by decide)
  apply octet_step (z:=617564) (by decide)
  apply octet_step (z:=65134) (by decide)
  exact octet_done (by decide)
private theorem basis_17_744 : octetBasin 131072 100 3 11495 65536 93230 531441=true := octet_join (by decide) basis_17_745 basis_17_746
private theorem basis_17_747 : octetBasin 131072 100 3 44263 65536 119650 177147=true := by decide
private theorem basis_17_743 : octetBasin 131072 100 4 11495 32768 62153 177147=true := octet_join (by decide) basis_17_744 basis_17_747
private theorem basis_17_748 : octetBasin 131072 100 4 27879 32768 50242 59049=true := by decide
private theorem basis_17_742 : octetBasin 131072 100 5 11495 16384 41435 59049=true := octet_join (by decide) basis_17_743 basis_17_748
private theorem basis_17_740 : octetBasin 131072 100 6 3303 8192 7940 19683=true := octet_join (by decide) basis_17_741 basis_17_742
private theorem basis_17_749 : octetBasin 131072 100 6 7399 8192 5927 6561=true := by decide
private theorem basis_17_739 : octetBasin 131072 100 7 3303 4096 5293 6561=true := octet_join (by decide) basis_17_740 basis_17_749
private theorem basis_17_727 : octetBasin 131072 100 8 1255 2048 4025 6561=true := octet_join (by decide) basis_17_728 basis_17_739
private theorem basis_17_725 : octetBasin 131072 100 9 231 1024 496 2187=true := octet_join (by decide) basis_17_726 basis_17_727
private theorem basis_17_754 : octetBasin 131072 100 5 743 16384 2683 59049=true := by decide
private theorem basis_17_757 : octetBasin 131072 100 3 8935 65536 217403 1594323=true := by decide
private theorem basis_17_759 : octetBasin 131072 100 2 41703 131072 169094 531441=true := by decide
private theorem basis_17_760 : octetBasin 131072 100 2 107239 131072 1304444 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1238206) (by decide)
  apply octet_step (z:=1175330) (by decide)
  apply octet_step (z:=123961) (by decide)
  apply octet_step (z:=117668) (by decide)
  apply octet_step (z:=111698) (by decide)
  apply octet_step (z:=318086) (by decide)
  apply octet_step (z:=100646) (by decide)
  exact octet_done (by decide)
private theorem basis_17_758 : octetBasin 131072 100 3 41703 65536 338188 531441=true := octet_join (by decide) basis_17_759 basis_17_760
private theorem basis_17_756 : octetBasin 131072 100 4 8935 32768 144935 531441=true := octet_join (by decide) basis_17_757 basis_17_758
private theorem basis_17_761 : octetBasin 131072 100 4 25319 32768 136885 177147=true := by decide
private theorem basis_17_755 : octetBasin 131072 100 5 8935 16384 96623 177147=true := octet_join (by decide) basis_17_756 basis_17_761
private theorem basis_17_753 : octetBasin 131072 100 6 743 8192 5366 59049=true := octet_join (by decide) basis_17_754 basis_17_755
private theorem basis_17_762 : octetBasin 131072 100 6 4839 8192 11630 19683=true := by decide
private theorem basis_17_752 : octetBasin 131072 100 7 743 4096 3577 19683=true := octet_join (by decide) basis_17_753 basis_17_762
private theorem basis_17_764 : octetBasin 131072 100 6 2791 8192 20128 59049=true := by decide
private theorem basis_17_766 : octetBasin 131072 100 5 6887 16384 74479 177147=true := by decide
private theorem basis_17_769 : octetBasin 131072 100 3 15079 65536 366869 1594323=true := by decide
private theorem basis_17_771 : octetBasin 131072 100 2 47847 131072 194005 531441=true := by decide
private theorem basis_17_772 : octetBasin 131072 100 2 113383 131072 1379177 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1309142) (by decide)
  apply octet_step (z:=1242665) (by decide)
  apply octet_step (z:=3538687) (by decide)
  apply octet_step (z:=90692702) (by decide)
  apply octet_step (z:=86087215) (by decide)
  apply octet_step (z:=245146799) (by decide)
  apply octet_step (z:=232697939) (by decide)
  apply octet_step (z:=662643746) (by decide)
  apply octet_step (z:=69888208) (by decide)
  apply octet_step (z:=2457008) (by decide)
  apply octet_step (z:=259139) (by decide)
  apply octet_step (z:=81994) (by decide)
  exact octet_done (by decide)
private theorem basis_17_770 : octetBasin 131072 100 3 47847 65536 388010 531441=true := octet_join (by decide) basis_17_771 basis_17_772
private theorem basis_17_768 : octetBasin 131072 100 4 15079 32768 244579 531441=true := octet_join (by decide) basis_17_769 basis_17_770
private theorem basis_17_773 : octetBasin 131072 100 4 31463 32768 1530899 1594323=true := by decide
private theorem basis_17_767 : octetBasin 131072 100 5 15079 16384 489158 531441=true := octet_join (by decide) basis_17_768 basis_17_773
private theorem basis_17_765 : octetBasin 131072 100 6 6887 8192 148958 177147=true := octet_join (by decide) basis_17_766 basis_17_767
private theorem basis_17_763 : octetBasin 131072 100 7 2791 4096 40256 59049=true := octet_join (by decide) basis_17_764 basis_17_765
private theorem basis_17_751 : octetBasin 131072 100 8 743 2048 7154 19683=true := octet_join (by decide) basis_17_752 basis_17_763
private theorem basis_17_776 : octetBasin 131072 100 6 1767 8192 4249 19683=true := by decide
private theorem basis_17_778 : octetBasin 131072 100 5 5863 16384 21136 59049=true := by decide
private theorem basis_17_780 : octetBasin 131072 100 4 14055 32768 75991 177147=true := by decide
private theorem basis_17_782 : octetBasin 131072 100 3 30439 65536 246847 531441=true := by decide
private theorem basis_17_784 : octetBasin 131072 100 2 63207 131072 2306555 4782969=true := by decide
private theorem basis_17_785 : octetBasin 131072 100 2 128743 131072 1566013 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=495497) (by decide)
  apply octet_step (z:=1411010) (by decide)
  apply octet_step (z:=1339361) (by decide)
  apply octet_step (z:=3814046) (by decide)
  apply octet_step (z:=3620366) (by decide)
  apply octet_step (z:=1145507) (by decide)
  apply octet_step (z:=362447) (by decide)
  apply octet_step (z:=1032128) (by decide)
  apply octet_step (z:=36287) (by decide)
  exact octet_done (by decide)
private theorem basis_17_783 : octetBasin 131072 100 3 63207 65536 1537703 1594323=true := octet_join (by decide) basis_17_784 basis_17_785
private theorem basis_17_781 : octetBasin 131072 100 4 30439 32768 493694 531441=true := octet_join (by decide) basis_17_782 basis_17_783
private theorem basis_17_779 : octetBasin 131072 100 5 14055 16384 151982 177147=true := octet_join (by decide) basis_17_780 basis_17_781
private theorem basis_17_777 : octetBasin 131072 100 6 5863 8192 42272 59049=true := octet_join (by decide) basis_17_778 basis_17_779
private theorem basis_17_775 : octetBasin 131072 100 7 1767 4096 8498 19683=true := octet_join (by decide) basis_17_776 basis_17_777
private theorem basis_17_786 : octetBasin 131072 100 7 3815 4096 6113 6561=true := by decide
private theorem basis_17_774 : octetBasin 131072 100 8 1767 2048 5665 6561=true := octet_join (by decide) basis_17_775 basis_17_786
private theorem basis_17_750 : octetBasin 131072 100 9 743 1024 4769 6561=true := octet_join (by decide) basis_17_751 basis_17_774
private theorem basis_17_724 : octetBasin 131072 100 10 231 512 992 2187=true := octet_join (by decide) basis_17_725 basis_17_750
private theorem basis_17_791 : octetBasin 131072 100 6 487 8192 1174 19683=true := by decide
private theorem basis_17_794 : octetBasin 131072 100 4 4583 32768 74357 531441=true := by decide
private theorem basis_17_797 : octetBasin 131072 100 2 20967 131072 255059 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=726326) (by decide)
  apply octet_step (z:=2068334) (by decide)
  apply octet_step (z:=1963304) (by decide)
  apply octet_step (z:=69023) (by decide)
  apply octet_step (z:=589670) (by decide)
  apply octet_step (z:=62192) (by decide)
  apply octet_step (z:=19682) (by decide)
  exact octet_done (by decide)
private theorem basis_17_798 : octetBasin 131072 100 2 86503 131072 350740 531441=true := by decide
private theorem basis_17_796 : octetBasin 131072 100 3 20967 65536 170039 531441=true := octet_join (by decide) basis_17_797 basis_17_798
private theorem basis_17_799 : octetBasin 131072 100 3 53735 65536 145253 177147=true := by decide
private theorem basis_17_795 : octetBasin 131072 100 4 20967 32768 113359 177147=true := octet_join (by decide) basis_17_796 basis_17_799
private theorem basis_17_793 : octetBasin 131072 100 5 4583 16384 49571 177147=true := octet_join (by decide) basis_17_794 basis_17_795
private theorem basis_17_801 : octetBasin 131072 100 4 12775 32768 23024 59049=true := by decide
private theorem basis_17_803 : octetBasin 131072 100 3 29159 65536 78823 177147=true := by decide
private theorem basis_17_805 : octetBasin 131072 100 2 61927 131072 251095 531441=true := by decide
private theorem basis_17_806 : octetBasin 131072 100 2 127463 131072 1550447 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=4415143) (by decide)
  apply octet_step (z:=12572813) (by decide)
  apply octet_step (z:=442013) (by decide)
  apply octet_step (z:=419570) (by decide)
  apply octet_step (z:=398267) (by decide)
  apply octet_step (z:=378044) (by decide)
  apply octet_step (z:=358850) (by decide)
  apply octet_step (z:=340631) (by decide)
  apply octet_step (z:=35926) (by decide)
  exact octet_done (by decide)
private theorem basis_17_804 : octetBasin 131072 100 3 61927 65536 502190 531441=true := octet_join (by decide) basis_17_805 basis_17_806
private theorem basis_17_802 : octetBasin 131072 100 4 29159 32768 157646 177147=true := octet_join (by decide) basis_17_803 basis_17_804
private theorem basis_17_800 : octetBasin 131072 100 5 12775 16384 46048 59049=true := octet_join (by decide) basis_17_801 basis_17_802
private theorem basis_17_792 : octetBasin 131072 100 6 4583 8192 33047 59049=true := octet_join (by decide) basis_17_793 basis_17_800
private theorem basis_17_790 : octetBasin 131072 100 7 487 4096 2348 19683=true := octet_join (by decide) basis_17_791 basis_17_792
private theorem basis_17_807 : octetBasin 131072 100 7 2535 4096 4063 6561=true := by decide
private theorem basis_17_789 : octetBasin 131072 100 8 487 2048 1565 6561=true := octet_join (by decide) basis_17_790 basis_17_807
private theorem basis_17_813 : octetBasin 131072 100 3 1511 65536 4090 177147=true := by decide
private theorem basis_17_815 : octetBasin 131072 100 2 34279 131072 416987 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=395813) (by decide)
  apply octet_step (z:=125239) (by decide)
  apply octet_step (z:=356642) (by decide)
  apply octet_step (z:=37615) (by decide)
  apply octet_step (z:=321353) (by decide)
  apply octet_step (z:=305036) (by decide)
  apply octet_step (z:=10724) (by decide)
  exact octet_done (by decide)
private theorem basis_17_816 : octetBasin 131072 100 2 99815 131072 404716 531441=true := by decide
private theorem basis_17_814 : octetBasin 131072 100 3 34279 65536 277991 531441=true := octet_join (by decide) basis_17_815 basis_17_816
private theorem basis_17_812 : octetBasin 131072 100 4 1511 32768 8180 177147=true := octet_join (by decide) basis_17_813 basis_17_814
private theorem basis_17_817 : octetBasin 131072 100 4 17895 32768 32251 59049=true := by decide
private theorem basis_17_811 : octetBasin 131072 100 5 1511 16384 5453 59049=true := octet_join (by decide) basis_17_812 basis_17_817
private theorem basis_17_818 : octetBasin 131072 100 5 9703 16384 11659 19683=true := by decide
private theorem basis_17_810 : octetBasin 131072 100 6 1511 8192 3635 19683=true := octet_join (by decide) basis_17_811 basis_17_818
private theorem basis_17_819 : octetBasin 131072 100 6 5607 8192 4492 6561=true := by decide
private theorem basis_17_809 : octetBasin 131072 100 7 1511 4096 2423 6561=true := octet_join (by decide) basis_17_810 basis_17_819
private theorem basis_17_820 : octetBasin 131072 100 7 3559 4096 1901 2187=true := by decide
private theorem basis_17_808 : octetBasin 131072 100 8 1511 2048 1615 2187=true := octet_join (by decide) basis_17_809 basis_17_820
private theorem basis_17_788 : octetBasin 131072 100 9 487 1024 1043 2187=true := octet_join (by decide) basis_17_789 basis_17_808
private theorem basis_17_821 : octetBasin 131072 100 9 999 1024 712 729=true := by decide
private theorem basis_17_787 : octetBasin 131072 100 10 487 512 695 729=true := octet_join (by decide) basis_17_788 basis_17_821
private theorem basis_17_723 : octetBasin 131072 100 11 231 256 661 729=true := octet_join (by decide) basis_17_724 basis_17_787
private theorem basis_17_567 : octetBasin 131072 100 12 103 128 593 729=true := octet_join (by decide) basis_17_568 basis_17_723
private theorem basis_17_479 : octetBasin 131072 100 13 39 64 152 243=true := octet_join (by decide) basis_17_480 basis_17_567
private theorem basis_17_375 : octetBasin 131072 100 14 7 32 20 81=true := octet_join (by decide) basis_17_376 basis_17_479
private theorem basis_17_822 : octetBasin 131072 100 14 23 32 20 27=true := by decide
private theorem basis_17_374 : octetBasin 131072 100 15 7 16 13 27=true := octet_join (by decide) basis_17_375 basis_17_822
private theorem basis_17_826 : octetBasin 131072 100 12 15 128 10 81=true := by decide
private theorem basis_17_828 : octetBasin 131072 100 11 79 256 76 243=true := by decide
private theorem basis_17_833 : octetBasin 131072 100 7 207 4096 334 6561=true := by decide
private theorem basis_17_835 : octetBasin 131072 100 6 2255 8192 5422 19683=true := by decide
private theorem basis_17_837 : octetBasin 131072 100 5 6351 16384 68687 177147=true := by decide
private theorem basis_17_839 : octetBasin 131072 100 4 14543 32768 26210 59049=true := by decide
private theorem basis_17_841 : octetBasin 131072 100 3 30927 65536 83602 177147=true := by decide
private theorem basis_17_843 : octetBasin 131072 100 2 63695 131072 774791 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=245149) (by decide)
  apply octet_step (z:=232703) (by decide)
  apply octet_step (z:=5963948) (by decide)
  apply octet_step (z:=1887032) (by decide)
  apply octet_step (z:=597071) (by decide)
  apply octet_step (z:=566752) (by decide)
  apply octet_step (z:=59777) (by decide)
  exact octet_done (by decide)
private theorem basis_17_844 : octetBasin 131072 100 2 129231 131072 523984 531441=true := by decide
private theorem basis_17_842 : octetBasin 131072 100 3 63695 65536 516527 531441=true := octet_join (by decide) basis_17_843 basis_17_844
private theorem basis_17_840 : octetBasin 131072 100 4 30927 32768 167204 177147=true := octet_join (by decide) basis_17_841 basis_17_842
private theorem basis_17_838 : octetBasin 131072 100 5 14543 16384 52420 59049=true := octet_join (by decide) basis_17_839 basis_17_840
private theorem basis_17_836 : octetBasin 131072 100 6 6351 8192 45791 59049=true := octet_join (by decide) basis_17_837 basis_17_838
private theorem basis_17_834 : octetBasin 131072 100 7 2255 4096 10844 19683=true := octet_join (by decide) basis_17_835 basis_17_836
private theorem basis_17_832 : octetBasin 131072 100 8 207 2048 668 6561=true := octet_join (by decide) basis_17_833 basis_17_834
private theorem basis_17_845 : octetBasin 131072 100 8 1231 2048 1316 2187=true := by decide
private theorem basis_17_831 : octetBasin 131072 100 9 207 1024 445 2187=true := octet_join (by decide) basis_17_832 basis_17_845
private theorem basis_17_849 : octetBasin 131072 100 6 719 8192 577 6561=true := by decide
private theorem basis_17_851 : octetBasin 131072 100 5 4815 16384 17360 59049=true := by decide
private theorem basis_17_853 : octetBasin 131072 100 4 13007 32768 7814 19683=true := by decide
private theorem basis_17_856 : octetBasin 131072 100 2 29391 131072 119177 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=339380) (by decide)
  apply octet_step (z:=35795) (by decide)
  apply octet_step (z:=33979) (by decide)
  apply octet_step (z:=32255) (by decide)
  apply octet_step (z:=826685) (by decide)
  apply octet_step (z:=261569) (by decide)
  apply octet_step (z:=82763) (by decide)
  apply octet_step (z:=8729) (by decide)
  exact octet_done (by decide)
private theorem basis_17_857 : octetBasin 131072 100 2 94927 131072 128299 177147=true := by decide
private theorem basis_17_855 : octetBasin 131072 100 3 29391 65536 79451 177147=true := octet_join (by decide) basis_17_856 basis_17_857
private theorem basis_17_858 : octetBasin 131072 100 3 62159 65536 56008 59049=true := by decide
private theorem basis_17_854 : octetBasin 131072 100 4 29391 32768 52967 59049=true := octet_join (by decide) basis_17_855 basis_17_858
private theorem basis_17_852 : octetBasin 131072 100 5 13007 16384 15628 19683=true := octet_join (by decide) basis_17_853 basis_17_854
private theorem basis_17_850 : octetBasin 131072 100 6 4815 8192 11573 19683=true := octet_join (by decide) basis_17_851 basis_17_852
private theorem basis_17_848 : octetBasin 131072 100 7 719 4096 1154 6561=true := octet_join (by decide) basis_17_849 basis_17_850
private theorem basis_17_860 : octetBasin 131072 100 6 2767 8192 6652 19683=true := by decide
private theorem basis_17_862 : octetBasin 131072 100 5 6863 16384 74222 177147=true := by decide
private theorem basis_17_866 : octetBasin 131072 100 2 15055 131072 61049 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=173852) (by decide)
  apply octet_step (z:=55009) (by decide)
  apply octet_step (z:=156653) (by decide)
  apply octet_step (z:=49567) (by decide)
  apply octet_step (z:=423458) (by decide)
  apply octet_step (z:=44662) (by decide)
  apply octet_step (z:=14132) (by decide)
  exact octet_done (by decide)
private theorem basis_17_867 : octetBasin 131072 100 2 80591 131072 108923 177147=true := by decide
private theorem basis_17_865 : octetBasin 131072 100 3 15055 65536 40699 177147=true := octet_join (by decide) basis_17_866 basis_17_867
private theorem basis_17_868 : octetBasin 131072 100 3 47823 65536 387818 531441=true := by decide
private theorem basis_17_864 : octetBasin 131072 100 4 15055 32768 81398 177147=true := octet_join (by decide) basis_17_865 basis_17_868
private theorem basis_17_869 : octetBasin 131072 100 4 31439 32768 56657 59049=true := by decide
private theorem basis_17_863 : octetBasin 131072 100 5 15055 16384 54265 59049=true := octet_join (by decide) basis_17_864 basis_17_869
private theorem basis_17_861 : octetBasin 131072 100 6 6863 8192 49481 59049=true := octet_join (by decide) basis_17_862 basis_17_863
private theorem basis_17_859 : octetBasin 131072 100 7 2767 4096 13304 19683=true := octet_join (by decide) basis_17_860 basis_17_861
private theorem basis_17_847 : octetBasin 131072 100 8 719 2048 2308 6561=true := octet_join (by decide) basis_17_848 basis_17_859
private theorem basis_17_871 : octetBasin 131072 100 7 1743 4096 8383 19683=true := by decide
private theorem basis_17_875 : octetBasin 131072 100 4 3791 32768 20503 177147=true := by decide
private theorem basis_17_878 : octetBasin 131072 100 2 20175 131072 245423 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=232961) (by decide)
  apply octet_step (z:=73711) (by decide)
  apply octet_step (z:=629720) (by decide)
  apply octet_step (z:=199250) (by decide)
  apply octet_step (z:=567404) (by decide)
  apply octet_step (z:=538595) (by decide)
  apply octet_step (z:=18935) (by decide)
  exact octet_done (by decide)
private theorem basis_17_879 : octetBasin 131072 100 2 85711 131072 347528 531441=true := by decide
private theorem basis_17_877 : octetBasin 131072 100 3 20175 65536 163615 531441=true := octet_join (by decide) basis_17_878 basis_17_879
private theorem basis_17_880 : octetBasin 131072 100 3 52943 65536 1288007 1594323=true := by decide
private theorem basis_17_876 : octetBasin 131072 100 4 20175 32768 327230 531441=true := octet_join (by decide) basis_17_877 basis_17_880
private theorem basis_17_874 : octetBasin 131072 100 5 3791 16384 41006 177147=true := octet_join (by decide) basis_17_875 basis_17_876
private theorem basis_17_881 : octetBasin 131072 100 5 11983 16384 43193 59049=true := by decide
private theorem basis_17_873 : octetBasin 131072 100 6 3791 8192 27337 59049=true := octet_join (by decide) basis_17_874 basis_17_881
private theorem basis_17_882 : octetBasin 131072 100 6 7887 8192 170585 177147=true := by decide
private theorem basis_17_872 : octetBasin 131072 100 7 3791 4096 54674 59049=true := octet_join (by decide) basis_17_873 basis_17_882
private theorem basis_17_870 : octetBasin 131072 100 8 1743 2048 16766 19683=true := octet_join (by decide) basis_17_871 basis_17_872
private theorem basis_17_846 : octetBasin 131072 100 9 719 1024 4616 6561=true := octet_join (by decide) basis_17_847 basis_17_870
private theorem basis_17_830 : octetBasin 131072 100 10 207 512 890 2187=true := octet_join (by decide) basis_17_831 basis_17_846
private theorem basis_17_885 : octetBasin 131072 100 8 463 2048 496 2187=true := by decide
private theorem basis_17_886 : octetBasin 131072 100 8 1487 2048 4769 6561=true := by decide
private theorem basis_17_884 : octetBasin 131072 100 9 463 1024 992 2187=true := octet_join (by decide) basis_17_885 basis_17_886
private theorem basis_17_887 : octetBasin 131072 100 9 975 1024 695 729=true := by decide
private theorem basis_17_883 : octetBasin 131072 100 10 463 512 661 729=true := octet_join (by decide) basis_17_884 basis_17_887
private theorem basis_17_829 : octetBasin 131072 100 11 207 256 593 729=true := octet_join (by decide) basis_17_830 basis_17_883
private theorem basis_17_827 : octetBasin 131072 100 12 79 128 152 243=true := octet_join (by decide) basis_17_828 basis_17_829
private theorem basis_17_825 : octetBasin 131072 100 13 15 64 20 81=true := octet_join (by decide) basis_17_826 basis_17_827
private theorem basis_17_894 : octetBasin 131072 100 7 47 4096 233 19683=true := by decide
private theorem basis_17_895 : octetBasin 131072 100 7 2095 4096 3358 6561=true := by decide
private theorem basis_17_893 : octetBasin 131072 100 8 47 2048 155 6561=true := octet_join (by decide) basis_17_894 basis_17_895
private theorem basis_17_896 : octetBasin 131072 100 8 1071 2048 1145 2187=true := by decide
private theorem basis_17_892 : octetBasin 131072 100 9 47 1024 103 2187=true := octet_join (by decide) basis_17_893 basis_17_896
private theorem basis_17_898 : octetBasin 131072 100 8 559 2048 1795 6561=true := by decide
private theorem basis_17_905 : octetBasin 131072 100 2 1583 131072 19273 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=18296) (by decide)
  apply octet_step (z:=5791) (by decide)
  apply octet_step (z:=49481) (by decide)
  apply octet_step (z:=46970) (by decide)
  apply octet_step (z:=14863) (by decide)
  apply octet_step (z:=4703) (by decide)
  apply octet_step (z:=4465) (by decide)
  apply octet_step (z:=157) (by decide)
  exact octet_done (by decide)
private theorem basis_17_906 : octetBasin 131072 100 2 67119 131072 2449304 4782969=true := by decide
private theorem basis_17_904 : octetBasin 131072 100 3 1583 65536 38546 1594323=true := octet_join (by decide) basis_17_905 basis_17_906
private theorem basis_17_907 : octetBasin 131072 100 3 34351 65536 278569 531441=true := by decide
private theorem basis_17_903 : octetBasin 131072 100 4 1583 32768 25697 531441=true := octet_join (by decide) basis_17_904 basis_17_907
private theorem basis_17_910 : octetBasin 131072 100 2 17967 131072 218564 1594323=true := by decide
private theorem basis_17_911 : octetBasin 131072 100 2 83503 131072 338575 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=321383) (by decide)
  apply octet_step (z:=2745575) (by decide)
  apply octet_step (z:=7818457) (by decide)
  apply octet_step (z:=824603) (by decide)
  apply octet_step (z:=7044569) (by decide)
  apply octet_step (z:=742982) (by decide)
  apply octet_step (z:=78362) (by decide)
  exact octet_done (by decide)
private theorem basis_17_909 : octetBasin 131072 100 3 17967 65536 145709 531441=true := octet_join (by decide) basis_17_910 basis_17_911
private theorem basis_17_912 : octetBasin 131072 100 3 50735 65536 137143 177147=true := by decide
private theorem basis_17_908 : octetBasin 131072 100 4 17967 32768 97139 177147=true := octet_join (by decide) basis_17_909 basis_17_912
private theorem basis_17_902 : octetBasin 131072 100 5 1583 16384 17131 177147=true := octet_join (by decide) basis_17_903 basis_17_908
private theorem basis_17_914 : octetBasin 131072 100 4 9775 32768 158557 531441=true := by decide
private theorem basis_17_916 : octetBasin 131072 100 3 26159 65536 1909250 4782969=true := by decide
private theorem basis_17_918 : octetBasin 131072 100 2 58927 131072 716789 1594323=true := by decide
private theorem basis_17_919 : octetBasin 131072 100 2 124463 131072 4541852 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=4311215) (by decide)
  apply octet_step (z:=4092287) (by decide)
  apply octet_step (z:=34960288) (by decide)
  apply octet_step (z:=409691) (by decide)
  apply octet_step (z:=1166663) (by decide)
  apply octet_step (z:=3322259) (by decide)
  apply octet_step (z:=1051184) (by decide)
  apply octet_step (z:=36956) (by decide)
  exact octet_done (by decide)
private theorem basis_17_917 : octetBasin 131072 100 3 58927 65536 1433578 1594323=true := octet_join (by decide) basis_17_918 basis_17_919
private theorem basis_17_915 : octetBasin 131072 100 4 26159 32768 1272833 1594323=true := octet_join (by decide) basis_17_916 basis_17_917
private theorem basis_17_913 : octetBasin 131072 100 5 9775 16384 317114 531441=true := octet_join (by decide) basis_17_914 basis_17_915
private theorem basis_17_901 : octetBasin 131072 100 6 1583 8192 34262 177147=true := octet_join (by decide) basis_17_902 basis_17_913
private theorem basis_17_924 : octetBasin 131072 100 2 5679 131072 23032 531441=true := by decide
private theorem basis_17_925 : octetBasin 131072 100 2 71215 131072 866258 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=822271) (by decide)
  apply octet_step (z:=21073931) (by decide)
  apply octet_step (z:=6667924) (by decide)
  apply octet_step (z:=703259) (by decide)
  apply octet_step (z:=6007931) (by decide)
  apply octet_step (z:=5702842) (by decide)
  apply octet_step (z:=601472) (by decide)
  apply octet_step (z:=7049) (by decide)
  exact octet_done (by decide)
private theorem basis_17_923 : octetBasin 131072 100 3 5679 65536 46064 531441=true := octet_join (by decide) basis_17_924 basis_17_925
private theorem basis_17_926 : octetBasin 131072 100 3 38447 65536 103928 177147=true := by decide
private theorem basis_17_922 : octetBasin 131072 100 4 5679 32768 30709 177147=true := octet_join (by decide) basis_17_923 basis_17_926
private theorem basis_17_927 : octetBasin 131072 100 4 22063 32768 357848 531441=true := by decide
private theorem basis_17_921 : octetBasin 131072 100 5 5679 16384 61418 177147=true := octet_join (by decide) basis_17_922 basis_17_927
private theorem basis_17_928 : octetBasin 131072 100 5 13871 16384 49997 59049=true := by decide
private theorem basis_17_920 : octetBasin 131072 100 6 5679 8192 40945 59049=true := octet_join (by decide) basis_17_921 basis_17_928
private theorem basis_17_900 : octetBasin 131072 100 7 1583 4096 22841 59049=true := octet_join (by decide) basis_17_901 basis_17_920
private theorem basis_17_931 : octetBasin 131072 100 5 3631 16384 39275 177147=true := by decide
private theorem basis_17_933 : octetBasin 131072 100 4 11823 32768 21308 59049=true := by decide
private theorem basis_17_935 : octetBasin 131072 100 3 28207 65536 76249 177147=true := by decide
private theorem basis_17_937 : octetBasin 131072 100 2 60975 131072 247234 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=234683) (by decide)
  apply octet_step (z:=222767) (by decide)
  apply octet_step (z:=634367) (by decide)
  apply octet_step (z:=16258157) (by decide)
  apply octet_step (z:=15432551) (by decide)
  apply octet_step (z:=131839811) (by decide)
  apply octet_step (z:=41714941) (by decide)
  apply octet_step (z:=118789820) (by decide)
  apply octet_step (z:=112757528) (by decide)
  apply octet_step (z:=3964132) (by decide)
  apply octet_step (z:=1254278) (by decide)
  apply octet_step (z:=396863) (by decide)
  apply octet_step (z:=1130132) (by decide)
  apply octet_step (z:=119195) (by decide)
  apply octet_step (z:=339430) (by decide)
  apply octet_step (z:=107399) (by decide)
  apply octet_step (z:=33982) (by decide)
  exact octet_done (by decide)
private theorem basis_17_938 : octetBasin 131072 100 2 126511 131072 1538864 1594323=true := by decide
private theorem basis_17_936 : octetBasin 131072 100 3 60975 65536 494468 531441=true := octet_join (by decide) basis_17_937 basis_17_938
private theorem basis_17_934 : octetBasin 131072 100 4 28207 32768 152498 177147=true := octet_join (by decide) basis_17_935 basis_17_936
private theorem basis_17_932 : octetBasin 131072 100 5 11823 16384 42616 59049=true := octet_join (by decide) basis_17_933 basis_17_934
private theorem basis_17_930 : octetBasin 131072 100 6 3631 8192 26183 59049=true := octet_join (by decide) basis_17_931 basis_17_932
private theorem basis_17_939 : octetBasin 131072 100 6 7727 8192 18569 19683=true := by decide
private theorem basis_17_929 : octetBasin 131072 100 7 3631 4096 17455 19683=true := octet_join (by decide) basis_17_930 basis_17_939
private theorem basis_17_899 : octetBasin 131072 100 8 1583 2048 15227 19683=true := octet_join (by decide) basis_17_900 basis_17_929
private theorem basis_17_897 : octetBasin 131072 100 9 559 1024 3590 6561=true := octet_join (by decide) basis_17_898 basis_17_899
private theorem basis_17_891 : octetBasin 131072 100 10 47 512 206 2187=true := octet_join (by decide) basis_17_892 basis_17_897
private theorem basis_17_944 : octetBasin 131072 100 6 303 8192 244 6561=true := by decide
private theorem basis_17_946 : octetBasin 131072 100 5 4399 16384 5287 19683=true := by decide
private theorem basis_17_950 : octetBasin 131072 100 2 12591 131072 17020 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=16159) (by decide)
  apply octet_step (z:=46018) (by decide)
  apply octet_step (z:=43685) (by decide)
  apply octet_step (z:=41471) (by decide)
  apply octet_step (z:=1062881) (by decide)
  apply octet_step (z:=3026726) (by decide)
  apply octet_step (z:=957676) (by decide)
  apply octet_step (z:=303016) (by decide)
  apply octet_step (z:=3551) (by decide)
  exact octet_done (by decide)
private theorem basis_17_951 : octetBasin 131072 100 2 78127 131072 316781 531441=true := by decide
private theorem basis_17_949 : octetBasin 131072 100 3 12591 65536 34040 177147=true := octet_join (by decide) basis_17_950 basis_17_951
private theorem basis_17_952 : octetBasin 131072 100 3 45359 65536 40871 59049=true := by decide
private theorem basis_17_948 : octetBasin 131072 100 4 12591 32768 22693 59049=true := octet_join (by decide) basis_17_949 basis_17_952
private theorem basis_17_953 : octetBasin 131072 100 4 28975 32768 156653 177147=true := by decide
private theorem basis_17_947 : octetBasin 131072 100 5 12591 16384 45386 59049=true := octet_join (by decide) basis_17_948 basis_17_953
private theorem basis_17_945 : octetBasin 131072 100 6 4399 8192 10574 19683=true := octet_join (by decide) basis_17_946 basis_17_947
private theorem basis_17_943 : octetBasin 131072 100 7 303 4096 488 6561=true := octet_join (by decide) basis_17_944 basis_17_945
private theorem basis_17_954 : octetBasin 131072 100 7 2351 4096 1256 2187=true := by decide
private theorem basis_17_942 : octetBasin 131072 100 8 303 2048 325 2187=true := octet_join (by decide) basis_17_943 basis_17_954
private theorem basis_17_956 : octetBasin 131072 100 7 1327 4096 2128 6561=true := by decide
private theorem basis_17_960 : octetBasin 131072 100 4 3375 32768 6085 59049=true := by decide
private theorem basis_17_962 : octetBasin 131072 100 3 19759 65536 160244 531441=true := by decide
private theorem basis_17_964 : octetBasin 131072 100 2 52527 131072 70994 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=202175) (by decide)
  apply octet_step (z:=1727183) (by decide)
  apply octet_step (z:=4918427) (by decide)
  apply octet_step (z:=14005993) (by decide)
  apply octet_step (z:=39884258) (by decide)
  apply octet_step (z:=1402181) (by decide)
  apply octet_step (z:=147887) (by decide)
  apply octet_step (z:=140378) (by decide)
  apply octet_step (z:=14806) (by decide)
  exact octet_done (by decide)
private theorem basis_17_965 : octetBasin 131072 100 2 118063 131072 478703 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=4089554) (by decide)
  apply octet_step (z:=3881884) (by decide)
  apply octet_step (z:=3684761) (by decide)
  apply octet_step (z:=1165882) (by decide)
  apply octet_step (z:=368894) (by decide)
  apply octet_step (z:=3151466) (by decide)
  apply octet_step (z:=110794) (by decide)
  exact octet_done (by decide)
private theorem basis_17_963 : octetBasin 131072 100 3 52527 65536 141988 177147=true := octet_join (by decide) basis_17_964 basis_17_965
private theorem basis_17_961 : octetBasin 131072 100 4 19759 32768 106829 177147=true := octet_join (by decide) basis_17_962 basis_17_963
private theorem basis_17_959 : octetBasin 131072 100 5 3375 16384 12170 59049=true := octet_join (by decide) basis_17_960 basis_17_961
private theorem basis_17_966 : octetBasin 131072 100 5 11567 16384 13898 19683=true := by decide
private theorem basis_17_958 : octetBasin 131072 100 6 3375 8192 8113 19683=true := octet_join (by decide) basis_17_959 basis_17_966
private theorem basis_17_967 : octetBasin 131072 100 6 7471 8192 53864 59049=true := by decide
private theorem basis_17_957 : octetBasin 131072 100 7 3375 4096 16226 19683=true := octet_join (by decide) basis_17_958 basis_17_967
private theorem basis_17_955 : octetBasin 131072 100 8 1327 2048 4256 6561=true := octet_join (by decide) basis_17_956 basis_17_957
private theorem basis_17_941 : octetBasin 131072 100 9 303 1024 650 2187=true := octet_join (by decide) basis_17_942 basis_17_955
private theorem basis_17_968 : octetBasin 131072 100 9 815 1024 581 729=true := by decide
private theorem basis_17_940 : octetBasin 131072 100 10 303 512 433 729=true := octet_join (by decide) basis_17_941 basis_17_968
private theorem basis_17_890 : octetBasin 131072 100 11 47 256 137 729=true := octet_join (by decide) basis_17_891 basis_17_940
private theorem basis_17_969 : octetBasin 131072 100 11 175 256 167 243=true := by decide
private theorem basis_17_889 : octetBasin 131072 100 12 47 128 91 243=true := octet_join (by decide) basis_17_890 basis_17_969
private theorem basis_17_976 : octetBasin 131072 100 6 111 8192 2429 177147=true := by decide
private theorem basis_17_978 : octetBasin 131072 100 5 4207 16384 15167 59049=true := by decide
private theorem basis_17_982 : octetBasin 131072 100 2 12399 131072 150835 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=47726) (by decide)
  apply octet_step (z:=45305) (by decide)
  apply octet_step (z:=43006) (by decide)
  apply octet_step (z:=367415) (by decide)
  apply octet_step (z:=1046276) (by decide)
  apply octet_step (z:=110350) (by decide)
  apply octet_step (z:=34916) (by decide)
  apply octet_step (z:=3683) (by decide)
  exact octet_done (by decide)
private theorem basis_17_983 : octetBasin 131072 100 2 77935 131072 2843990 4782969=true := by decide
private theorem basis_17_981 : octetBasin 131072 100 3 12399 65536 301670 1594323=true := octet_join (by decide) basis_17_982 basis_17_983
private theorem basis_17_984 : octetBasin 131072 100 3 45167 65536 366277 531441=true := by decide
private theorem basis_17_980 : octetBasin 131072 100 4 12399 32768 201113 531441=true := octet_join (by decide) basis_17_981 basis_17_984
private theorem basis_17_987 : octetBasin 131072 100 2 28783 131072 350126 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=110783) (by decide)
  apply octet_step (z:=946424) (by decide)
  apply octet_step (z:=898370) (by decide)
  apply octet_step (z:=284251) (by decide)
  apply octet_step (z:=809453) (by decide)
  apply octet_step (z:=256117) (by decide)
  apply octet_step (z:=27013) (by decide)
  exact octet_done (by decide)
private theorem basis_17_988 : octetBasin 131072 100 2 94319 131072 382429 531441=true := by decide
private theorem basis_17_986 : octetBasin 131072 100 3 28783 65536 233417 531441=true := octet_join (by decide) basis_17_987 basis_17_988
private theorem basis_17_989 : octetBasin 131072 100 3 61551 65536 166379 177147=true := by decide
private theorem basis_17_985 : octetBasin 131072 100 4 28783 32768 155611 177147=true := octet_join (by decide) basis_17_986 basis_17_989
private theorem basis_17_979 : octetBasin 131072 100 5 12399 16384 134075 177147=true := octet_join (by decide) basis_17_980 basis_17_985
private theorem basis_17_977 : octetBasin 131072 100 6 4207 8192 30334 59049=true := octet_join (by decide) basis_17_978 basis_17_979
private theorem basis_17_975 : octetBasin 131072 100 7 111 4096 1619 59049=true := octet_join (by decide) basis_17_976 basis_17_977
private theorem basis_17_990 : octetBasin 131072 100 7 2159 4096 10381 19683=true := by decide
private theorem basis_17_974 : octetBasin 131072 100 8 111 2048 1079 19683=true := octet_join (by decide) basis_17_975 basis_17_990
private theorem basis_17_992 : octetBasin 131072 100 7 1135 4096 1820 6561=true := by decide
private theorem basis_17_995 : octetBasin 131072 100 5 3183 16384 11477 59049=true := by decide
private theorem basis_17_999 : octetBasin 131072 100 2 11375 131072 15376 177147=true := by decide
private theorem basis_17_1000 : octetBasin 131072 100 2 76911 131072 311849 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=888043) (by decide)
  apply octet_step (z:=2528846) (by decide)
  apply octet_step (z:=2400430) (by decide)
  apply octet_step (z:=759512) (by decide)
  apply octet_step (z:=240317) (by decide)
  apply octet_step (z:=228116) (by decide)
  apply octet_step (z:=8020) (by decide)
  exact octet_done (by decide)
private theorem basis_17_998 : octetBasin 131072 100 3 11375 65536 30752 177147=true := octet_join (by decide) basis_17_999 basis_17_1000
private theorem basis_17_1001 : octetBasin 131072 100 3 44143 65536 39775 59049=true := by decide
private theorem basis_17_997 : octetBasin 131072 100 4 11375 32768 20501 59049=true := octet_join (by decide) basis_17_998 basis_17_1001
private theorem basis_17_1002 : octetBasin 131072 100 4 27759 32768 16675 19683=true := by decide
private theorem basis_17_996 : octetBasin 131072 100 5 11375 16384 13667 19683=true := octet_join (by decide) basis_17_997 basis_17_1002
private theorem basis_17_994 : octetBasin 131072 100 6 3183 8192 7651 19683=true := octet_join (by decide) basis_17_995 basis_17_996
private theorem basis_17_1007 : octetBasin 131072 100 2 7279 131072 88559 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=756566) (by decide)
  apply octet_step (z:=239383) (by decide)
  apply octet_step (z:=75743) (by decide)
  apply octet_step (z:=215693) (by decide)
  apply octet_step (z:=7583) (by decide)
  apply octet_step (z:=64790) (by decide)
  apply octet_step (z:=20501) (by decide)
  apply octet_step (z:=721) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1008 : octetBasin 131072 100 2 72815 131072 295240 531441=true := by decide
private theorem basis_17_1006 : octetBasin 131072 100 3 7279 65536 59039 531441=true := octet_join (by decide) basis_17_1007 basis_17_1008
private theorem basis_17_1009 : octetBasin 131072 100 3 40047 65536 108253 177147=true := by decide
private theorem basis_17_1005 : octetBasin 131072 100 4 7279 32768 39359 177147=true := octet_join (by decide) basis_17_1006 basis_17_1009
private theorem basis_17_1010 : octetBasin 131072 100 4 23663 32768 42644 59049=true := by decide
private theorem basis_17_1004 : octetBasin 131072 100 5 7279 16384 26239 59049=true := octet_join (by decide) basis_17_1005 basis_17_1010
private theorem basis_17_1014 : octetBasin 131072 100 2 15471 131072 188203 1594323=true := by decide
private theorem basis_17_1015 : octetBasin 131072 100 2 81007 131072 2956094 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=8417945) (by decide)
  apply octet_step (z:=2663491) (by decide)
  apply octet_step (z:=842746) (by decide)
  apply octet_step (z:=799955) (by decide)
  apply octet_step (z:=759334) (by decide)
  apply octet_step (z:=240259) (by decide)
  apply octet_step (z:=25340) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1013 : octetBasin 131072 100 3 15471 65536 376406 1594323=true := octet_join (by decide) basis_17_1014 basis_17_1015
private theorem basis_17_1016 : octetBasin 131072 100 3 48239 65536 391189 531441=true := by decide
private theorem basis_17_1012 : octetBasin 131072 100 4 15471 32768 250937 531441=true := octet_join (by decide) basis_17_1013 basis_17_1016
private theorem basis_17_1017 : octetBasin 131072 100 4 31855 32768 172219 177147=true := by decide
private theorem basis_17_1011 : octetBasin 131072 100 5 15471 16384 167291 177147=true := octet_join (by decide) basis_17_1012 basis_17_1017
private theorem basis_17_1003 : octetBasin 131072 100 6 7279 8192 52478 59049=true := octet_join (by decide) basis_17_1004 basis_17_1011
private theorem basis_17_993 : octetBasin 131072 100 7 3183 4096 15302 19683=true := octet_join (by decide) basis_17_994 basis_17_1003
private theorem basis_17_991 : octetBasin 131072 100 8 1135 2048 3640 6561=true := octet_join (by decide) basis_17_992 basis_17_993
private theorem basis_17_973 : octetBasin 131072 100 9 111 1024 719 6561=true := octet_join (by decide) basis_17_974 basis_17_991
private theorem basis_17_1020 : octetBasin 131072 100 7 623 4096 1000 6561=true := by decide
private theorem basis_17_1024 : octetBasin 131072 100 4 2671 32768 4816 59049=true := by decide
private theorem basis_17_1027 : octetBasin 131072 100 2 19055 131072 77267 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=73345) (by decide)
  apply octet_step (z:=69623) (by decide)
  apply octet_step (z:=66089) (by decide)
  apply octet_step (z:=188203) (by decide)
  apply octet_step (z:=59549) (by decide)
  apply octet_step (z:=56528) (by decide)
  apply octet_step (z:=1988) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1028 : octetBasin 131072 100 2 84591 131072 114329 177147=true := by decide
private theorem basis_17_1026 : octetBasin 131072 100 3 19055 65536 51511 177147=true := octet_join (by decide) basis_17_1027 basis_17_1028
private theorem basis_17_1029 : octetBasin 131072 100 3 51823 65536 420254 531441=true := by decide
private theorem basis_17_1025 : octetBasin 131072 100 4 19055 32768 103022 177147=true := octet_join (by decide) basis_17_1026 basis_17_1029
private theorem basis_17_1023 : octetBasin 131072 100 5 2671 16384 9632 59049=true := octet_join (by decide) basis_17_1024 basis_17_1025
private theorem basis_17_1030 : octetBasin 131072 100 5 10863 16384 13052 19683=true := by decide
private theorem basis_17_1022 : octetBasin 131072 100 6 2671 8192 6421 19683=true := octet_join (by decide) basis_17_1023 basis_17_1030
private theorem basis_17_1032 : octetBasin 131072 100 5 6767 16384 24394 59049=true := by decide
private theorem basis_17_1035 : octetBasin 131072 100 3 14959 65536 40439 177147=true := by decide
private theorem basis_17_1037 : octetBasin 131072 100 2 47727 131072 193519 531441=true := by decide
private theorem basis_17_1038 : octetBasin 131072 100 2 113263 131072 1377719 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1307758) (by decide)
  apply octet_step (z:=1241351) (by decide)
  apply octet_step (z:=1178315) (by decide)
  apply octet_step (z:=372827) (by decide)
  apply octet_step (z:=1061687) (by decide)
  apply octet_step (z:=3023324) (by decide)
  apply octet_step (z:=956600) (by decide)
  apply octet_step (z:=100892) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1036 : octetBasin 131072 100 3 47727 65536 387038 531441=true := octet_join (by decide) basis_17_1037 basis_17_1038
private theorem basis_17_1034 : octetBasin 131072 100 4 14959 32768 80878 177147=true := octet_join (by decide) basis_17_1035 basis_17_1036
private theorem basis_17_1041 : octetBasin 131072 100 2 31343 131072 1143800 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1085723) (by decide)
  apply octet_step (z:=9275309) (by decide)
  apply octet_step (z:=2934767) (by decide)
  apply octet_step (z:=25071632) (by decide)
  apply octet_step (z:=881425) (by decide)
  apply octet_step (z:=92963) (by decide)
  apply octet_step (z:=9805) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1042 : octetBasin 131072 100 2 96879 131072 1178428 1594323=true := by decide
private theorem basis_17_1040 : octetBasin 131072 100 3 31343 65536 762533 1594323=true := octet_join (by decide) basis_17_1041 basis_17_1042
private theorem basis_17_1043 : octetBasin 131072 100 3 64111 65536 519898 531441=true := by decide
private theorem basis_17_1039 : octetBasin 131072 100 4 31343 32768 508355 531441=true := octet_join (by decide) basis_17_1040 basis_17_1043
private theorem basis_17_1033 : octetBasin 131072 100 5 14959 16384 161756 177147=true := octet_join (by decide) basis_17_1034 basis_17_1039
private theorem basis_17_1031 : octetBasin 131072 100 6 6767 8192 48788 59049=true := octet_join (by decide) basis_17_1032 basis_17_1033
private theorem basis_17_1021 : octetBasin 131072 100 7 2671 4096 12842 19683=true := octet_join (by decide) basis_17_1022 basis_17_1031
private theorem basis_17_1019 : octetBasin 131072 100 8 623 2048 2000 6561=true := octet_join (by decide) basis_17_1020 basis_17_1021
private theorem basis_17_1045 : octetBasin 131072 100 7 1647 4096 880 2187=true := by decide
private theorem basis_17_1048 : octetBasin 131072 100 5 3695 16384 4441 19683=true := by decide
private theorem basis_17_1050 : octetBasin 131072 100 4 11887 32768 21424 59049=true := by decide
private theorem basis_17_1052 : octetBasin 131072 100 3 28271 65536 76423 177147=true := by decide
private theorem basis_17_1054 : octetBasin 131072 100 2 61039 131072 247495 531441=true := by decide
private theorem basis_17_1055 : octetBasin 131072 100 2 126575 131072 1539647 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=4384388) (by decide)
  apply octet_step (z:=1387250) (by decide)
  apply octet_step (z:=1316807) (by decide)
  apply octet_step (z:=1249939) (by decide)
  apply octet_step (z:=395489) (by decide)
  apply octet_step (z:=1126223) (by decide)
  apply octet_step (z:=1069033) (by decide)
  apply octet_step (z:=3044243) (by decide)
  apply octet_step (z:=963218) (by decide)
  apply octet_step (z:=304769) (by decide)
  apply octet_step (z:=289295) (by decide)
  apply octet_step (z:=91535) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1053 : octetBasin 131072 100 3 61039 65536 494990 531441=true := octet_join (by decide) basis_17_1054 basis_17_1055
private theorem basis_17_1051 : octetBasin 131072 100 4 28271 32768 152846 177147=true := octet_join (by decide) basis_17_1052 basis_17_1053
private theorem basis_17_1049 : octetBasin 131072 100 5 11887 16384 42848 59049=true := octet_join (by decide) basis_17_1050 basis_17_1051
private theorem basis_17_1047 : octetBasin 131072 100 6 3695 8192 8882 19683=true := octet_join (by decide) basis_17_1048 basis_17_1049
private theorem basis_17_1056 : octetBasin 131072 100 6 7791 8192 6241 6561=true := by decide
private theorem basis_17_1046 : octetBasin 131072 100 7 3695 4096 5921 6561=true := octet_join (by decide) basis_17_1047 basis_17_1056
private theorem basis_17_1044 : octetBasin 131072 100 8 1647 2048 1760 2187=true := octet_join (by decide) basis_17_1045 basis_17_1046
private theorem basis_17_1018 : octetBasin 131072 100 9 623 1024 1333 2187=true := octet_join (by decide) basis_17_1019 basis_17_1044
private theorem basis_17_972 : octetBasin 131072 100 10 111 512 479 2187=true := octet_join (by decide) basis_17_973 basis_17_1018
private theorem basis_17_1058 : octetBasin 131072 100 9 367 1024 262 729=true := by decide
private theorem basis_17_1060 : octetBasin 131072 100 8 879 2048 940 2187=true := by decide
private theorem basis_17_1063 : octetBasin 131072 100 6 1903 8192 4576 19683=true := by decide
private theorem basis_17_1067 : octetBasin 131072 100 3 5999 65536 16220 177147=true := by decide
private theorem basis_17_1069 : octetBasin 131072 100 2 38767 131072 471572 1594323=true := by decide
private theorem basis_17_1070 : octetBasin 131072 100 2 104303 131072 422911 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=10838771) (by decide)
  apply octet_step (z:=10288367) (by decide)
  apply octet_step (z:=87893207) (by decide)
  apply octet_step (z:=83429882) (by decide)
  apply octet_step (z:=79193213) (by decide)
  apply octet_step (z:=75171685) (by decide)
  apply octet_step (z:=7928264) (by decide)
  apply octet_step (z:=836185) (by decide)
  apply octet_step (z:=264575) (by decide)
  apply octet_step (z:=2260264) (by decide)
  apply octet_step (z:=79463) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1068 : octetBasin 131072 100 3 38767 65536 314381 531441=true := octet_join (by decide) basis_17_1069 basis_17_1070
private theorem basis_17_1066 : octetBasin 131072 100 4 5999 32768 32440 177147=true := octet_join (by decide) basis_17_1067 basis_17_1068
private theorem basis_17_1071 : octetBasin 131072 100 4 22383 32768 363041 531441=true := by decide
private theorem basis_17_1065 : octetBasin 131072 100 5 5999 16384 64880 177147=true := octet_join (by decide) basis_17_1066 basis_17_1071
private theorem basis_17_1072 : octetBasin 131072 100 5 14191 16384 51151 59049=true := by decide
private theorem basis_17_1064 : octetBasin 131072 100 6 5999 8192 43253 59049=true := octet_join (by decide) basis_17_1065 basis_17_1072
private theorem basis_17_1062 : octetBasin 131072 100 7 1903 4096 9152 19683=true := octet_join (by decide) basis_17_1063 basis_17_1064
private theorem basis_17_1073 : octetBasin 131072 100 7 3951 4096 6331 6561=true := by decide
private theorem basis_17_1061 : octetBasin 131072 100 8 1903 2048 6101 6561=true := octet_join (by decide) basis_17_1062 basis_17_1073
private theorem basis_17_1059 : octetBasin 131072 100 9 879 1024 1880 2187=true := octet_join (by decide) basis_17_1060 basis_17_1061
private theorem basis_17_1057 : octetBasin 131072 100 10 367 512 524 729=true := octet_join (by decide) basis_17_1058 basis_17_1059
private theorem basis_17_971 : octetBasin 131072 100 11 111 256 319 729=true := octet_join (by decide) basis_17_972 basis_17_1057
private theorem basis_17_1078 : octetBasin 131072 100 7 239 4096 1154 19683=true := by decide
private theorem basis_17_1081 : octetBasin 131072 100 5 2287 16384 74222 531441=true := by decide
private theorem basis_17_1083 : octetBasin 131072 100 4 10479 32768 56657 177147=true := by decide
private theorem basis_17_1085 : octetBasin 131072 100 3 26863 65536 217846 531441=true := by decide
private theorem basis_17_1087 : octetBasin 131072 100 2 59631 131072 725350 1594323=true := by decide
private theorem basis_17_1088 : octetBasin 131072 100 2 125167 131072 4567535 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=39020318) (by decide)
  apply octet_step (z:=12346273) (by decide)
  apply octet_step (z:=11719316) (by decide)
  apply octet_step (z:=1236023) (by decide)
  apply octet_step (z:=3519773) (by decide)
  apply octet_step (z:=1113679) (by decide)
  apply octet_step (z:=1057126) (by decide)
  apply octet_step (z:=111494) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1086 : octetBasin 131072 100 3 59631 65536 1450700 1594323=true := octet_join (by decide) basis_17_1087 basis_17_1088
private theorem basis_17_1084 : octetBasin 131072 100 4 26863 32768 435692 531441=true := octet_join (by decide) basis_17_1085 basis_17_1086
private theorem basis_17_1082 : octetBasin 131072 100 5 10479 16384 113314 177147=true := octet_join (by decide) basis_17_1083 basis_17_1084
private theorem basis_17_1080 : octetBasin 131072 100 6 2287 8192 49481 177147=true := octet_join (by decide) basis_17_1081 basis_17_1082
private theorem basis_17_1093 : octetBasin 131072 100 2 6383 131072 25886 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=8191) (by decide)
  apply octet_step (z:=209951) (by decide)
  apply octet_step (z:=597871) (by decide)
  apply octet_step (z:=1702534) (by decide)
  apply octet_step (z:=538694) (by decide)
  apply octet_step (z:=56816) (by decide)
  apply octet_step (z:=17981) (by decide)
  apply octet_step (z:=5690) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1094 : octetBasin 131072 100 2 71919 131072 97202 177147=true := by decide
private theorem basis_17_1092 : octetBasin 131072 100 3 6383 65536 17257 177147=true := octet_join (by decide) basis_17_1093 basis_17_1094
private theorem basis_17_1095 : octetBasin 131072 100 3 39151 65536 317492 531441=true := by decide
private theorem basis_17_1091 : octetBasin 131072 100 4 6383 32768 34514 177147=true := octet_join (by decide) basis_17_1092 basis_17_1095
private theorem basis_17_1096 : octetBasin 131072 100 4 22767 32768 41029 59049=true := by decide
private theorem basis_17_1090 : octetBasin 131072 100 5 6383 16384 23009 59049=true := octet_join (by decide) basis_17_1091 basis_17_1096
private theorem basis_17_1097 : octetBasin 131072 100 5 14575 16384 157601 177147=true := by decide
private theorem basis_17_1089 : octetBasin 131072 100 6 6383 8192 46018 59049=true := octet_join (by decide) basis_17_1090 basis_17_1097
private theorem basis_17_1079 : octetBasin 131072 100 7 2287 4096 32987 59049=true := octet_join (by decide) basis_17_1080 basis_17_1089
private theorem basis_17_1077 : octetBasin 131072 100 8 239 2048 2308 19683=true := octet_join (by decide) basis_17_1078 basis_17_1079
private theorem basis_17_1102 : octetBasin 131072 100 4 1263 32768 20503 531441=true := by decide
private theorem basis_17_1105 : octetBasin 131072 100 2 17647 131072 1932011 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=5501708) (by decide)
  apply octet_step (z:=580259) (by decide)
  apply octet_step (z:=183599) (by decide)
  apply octet_step (z:=522830) (by decide)
  apply octet_step (z:=496282) (by decide)
  apply octet_step (z:=52343) (by decide)
  apply octet_step (z:=16562) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1106 : octetBasin 131072 100 2 83183 131072 3035488 4782969=true := by decide
private theorem basis_17_1104 : octetBasin 131072 100 3 17647 65536 1288007 4782969=true := octet_join (by decide) basis_17_1105 basis_17_1106
private theorem basis_17_1107 : octetBasin 131072 100 3 50415 65536 1226497 1594323=true := by decide
private theorem basis_17_1103 : octetBasin 131072 100 4 17647 32768 858671 1594323=true := octet_join (by decide) basis_17_1104 basis_17_1107
private theorem basis_17_1101 : octetBasin 131072 100 5 1263 16384 41006 531441=true := octet_join (by decide) basis_17_1102 basis_17_1103
private theorem basis_17_1108 : octetBasin 131072 100 5 9455 16384 102242 177147=true := by decide
private theorem basis_17_1100 : octetBasin 131072 100 6 1263 8192 27337 177147=true := octet_join (by decide) basis_17_1101 basis_17_1108
private theorem basis_17_1111 : octetBasin 131072 100 4 5359 32768 86933 531441=true := by decide
private theorem basis_17_1113 : octetBasin 131072 100 3 21743 65536 1586942 4782969=true := by decide
private theorem basis_17_1115 : octetBasin 131072 100 2 54511 131072 663071 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1888201) (by decide)
  apply octet_step (z:=597439) (by decide)
  apply octet_step (z:=5103911) (by decide)
  apply octet_step (z:=4844729) (by decide)
  apply octet_step (z:=1532903) (by decide)
  apply octet_step (z:=4365184) (by decide)
  apply octet_step (z:=51155) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1116 : octetBasin 131072 100 2 120047 131072 4380698 4782969=true := by decide
private theorem basis_17_1114 : octetBasin 131072 100 3 54511 65536 1326142 1594323=true := octet_join (by decide) basis_17_1115 basis_17_1116
private theorem basis_17_1112 : octetBasin 131072 100 4 21743 32768 1057961 1594323=true := octet_join (by decide) basis_17_1113 basis_17_1114
private theorem basis_17_1110 : octetBasin 131072 100 5 5359 16384 173866 531441=true := octet_join (by decide) basis_17_1111 basis_17_1112
private theorem basis_17_1120 : octetBasin 131072 100 2 13551 131072 164845 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=52159) (by decide)
  apply octet_step (z:=445601) (by decide)
  apply octet_step (z:=422975) (by decide)
  apply octet_step (z:=1204490) (by decide)
  apply octet_step (z:=127037) (by decide)
  apply octet_step (z:=40196) (by decide)
  apply octet_step (z:=4240) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1121 : octetBasin 131072 100 2 79087 131072 2886020 4782969=true := by decide
private theorem basis_17_1119 : octetBasin 131072 100 3 13551 65536 329690 1594323=true := octet_join (by decide) basis_17_1120 basis_17_1121
private theorem basis_17_1122 : octetBasin 131072 100 3 46319 65536 3380555 4782969=true := by decide
private theorem basis_17_1118 : octetBasin 131072 100 4 13551 32768 659380 1594323=true := octet_join (by decide) basis_17_1119 basis_17_1122
private theorem basis_17_1123 : octetBasin 131072 100 4 29935 32768 4369625 4782969=true := by decide
private theorem basis_17_1117 : octetBasin 131072 100 5 13551 16384 1318760 1594323=true := octet_join (by decide) basis_17_1118 basis_17_1123
private theorem basis_17_1109 : octetBasin 131072 100 6 5359 8192 347732 531441=true := octet_join (by decide) basis_17_1110 basis_17_1117
private theorem basis_17_1099 : octetBasin 131072 100 7 1263 4096 54674 177147=true := octet_join (by decide) basis_17_1100 basis_17_1109
private theorem basis_17_1126 : octetBasin 131072 100 5 3311 16384 35812 177147=true := by decide
private theorem basis_17_1130 : octetBasin 131072 100 2 11503 131072 139934 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=132830) (by decide)
  apply octet_step (z:=378260) (by decide)
  apply octet_step (z:=39896) (by decide)
  apply octet_step (z:=12626) (by decide)
  apply octet_step (z:=35963) (by decide)
  apply octet_step (z:=34138) (by decide)
  apply octet_step (z:=3601) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1131 : octetBasin 131072 100 2 77039 131072 2811287 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=296503) (by decide)
  apply octet_step (z:=844343) (by decide)
  apply octet_step (z:=2404403) (by decide)
  apply octet_step (z:=760769) (by decide)
  apply octet_step (z:=240713) (by decide)
  apply octet_step (z:=228491) (by decide)
  apply octet_step (z:=216890) (by decide)
  apply octet_step (z:=68627) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1129 : octetBasin 131072 100 3 11503 65536 279868 1594323=true := octet_join (by decide) basis_17_1130 basis_17_1131
private theorem basis_17_1132 : octetBasin 131072 100 3 44271 65536 3231089 4782969=true := by decide
private theorem basis_17_1128 : octetBasin 131072 100 4 11503 32768 559736 1594323=true := octet_join (by decide) basis_17_1129 basis_17_1132
private theorem basis_17_1133 : octetBasin 131072 100 4 27887 32768 452299 531441=true := by decide
private theorem basis_17_1127 : octetBasin 131072 100 5 11503 16384 373157 531441=true := octet_join (by decide) basis_17_1128 basis_17_1133
private theorem basis_17_1125 : octetBasin 131072 100 6 3311 8192 71624 177147=true := octet_join (by decide) basis_17_1126 basis_17_1127
private theorem basis_17_1134 : octetBasin 131072 100 6 7407 8192 53399 59049=true := by decide
private theorem basis_17_1124 : octetBasin 131072 100 7 3311 4096 47749 59049=true := octet_join (by decide) basis_17_1125 basis_17_1134
private theorem basis_17_1098 : octetBasin 131072 100 8 1263 2048 36449 59049=true := octet_join (by decide) basis_17_1099 basis_17_1124
private theorem basis_17_1076 : octetBasin 131072 100 9 239 1024 4616 19683=true := octet_join (by decide) basis_17_1077 basis_17_1098
private theorem basis_17_1138 : octetBasin 131072 100 6 751 8192 5422 59049=true := by decide
private theorem basis_17_1141 : octetBasin 131072 100 4 4847 32768 26210 177147=true := by decide
private theorem basis_17_1144 : octetBasin 131072 100 2 21231 131072 774791 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=245149) (by decide)
  apply octet_step (z:=232703) (by decide)
  apply octet_step (z:=5963948) (by decide)
  apply octet_step (z:=1887032) (by decide)
  apply octet_step (z:=597071) (by decide)
  apply octet_step (z:=566752) (by decide)
  apply octet_step (z:=59777) (by decide)
  apply octet_step (z:=56744) (by decide)
  apply octet_step (z:=665) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1145 : octetBasin 131072 100 2 86767 131072 1055425 1594323=true := by decide
private theorem basis_17_1143 : octetBasin 131072 100 3 21231 65536 516527 1594323=true := octet_join (by decide) basis_17_1144 basis_17_1145
private theorem basis_17_1146 : octetBasin 131072 100 3 53999 65536 437896 531441=true := by decide
private theorem basis_17_1142 : octetBasin 131072 100 4 21231 32768 344351 531441=true := octet_join (by decide) basis_17_1143 basis_17_1146
private theorem basis_17_1140 : octetBasin 131072 100 5 4847 16384 52420 177147=true := octet_join (by decide) basis_17_1141 basis_17_1142
private theorem basis_17_1148 : octetBasin 131072 100 4 13039 32768 634472 1594323=true := by decide
private theorem basis_17_1151 : octetBasin 131072 100 2 29423 131072 1073726 4782969=true := by decide
private theorem basis_17_1152 : octetBasin 131072 100 2 94959 131072 1155070 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=9867743) (by decide)
  apply octet_step (z:=28099943) (by decide)
  apply octet_step (z:=240056945) (by decide)
  apply octet_step (z:=8439502) (by decide)
  apply octet_step (z:=24032807) (by decide)
  apply octet_step (z:=22812392) (by decide)
  apply octet_step (z:=2405996) (by decide)
  apply octet_step (z:=2283821) (by decide)
  apply octet_step (z:=240872) (by decide)
  apply octet_step (z:=25406) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1150 : octetBasin 131072 100 3 29423 65536 715817 1594323=true := octet_join (by decide) basis_17_1151 basis_17_1152
private theorem basis_17_1153 : octetBasin 131072 100 3 62191 65536 504326 531441=true := by decide
private theorem basis_17_1149 : octetBasin 131072 100 4 29423 32768 477211 531441=true := octet_join (by decide) basis_17_1150 basis_17_1153
private theorem basis_17_1147 : octetBasin 131072 100 5 13039 16384 422981 531441=true := octet_join (by decide) basis_17_1148 basis_17_1149
private theorem basis_17_1139 : octetBasin 131072 100 6 4847 8192 104840 177147=true := octet_join (by decide) basis_17_1140 basis_17_1147
private theorem basis_17_1137 : octetBasin 131072 100 7 751 4096 10844 59049=true := octet_join (by decide) basis_17_1138 basis_17_1139
private theorem basis_17_1154 : octetBasin 131072 100 7 2799 4096 13456 19683=true := by decide
private theorem basis_17_1136 : octetBasin 131072 100 8 751 2048 7229 19683=true := octet_join (by decide) basis_17_1137 basis_17_1154
private theorem basis_17_1155 : octetBasin 131072 100 8 1775 2048 5690 6561=true := by decide
private theorem basis_17_1135 : octetBasin 131072 100 9 751 1024 4819 6561=true := octet_join (by decide) basis_17_1136 basis_17_1155
private theorem basis_17_1075 : octetBasin 131072 100 10 239 512 3077 6561=true := octet_join (by decide) basis_17_1076 basis_17_1135
private theorem basis_17_1159 : octetBasin 131072 100 7 495 4096 7154 59049=true := by decide
private theorem basis_17_1160 : octetBasin 131072 100 7 2543 4096 12226 19683=true := by decide
private theorem basis_17_1158 : octetBasin 131072 100 8 495 2048 4769 19683=true := octet_join (by decide) basis_17_1159 basis_17_1160
private theorem basis_17_1161 : octetBasin 131072 100 8 1519 2048 4870 6561=true := by decide
private theorem basis_17_1157 : octetBasin 131072 100 9 495 1024 3179 6561=true := octet_join (by decide) basis_17_1158 basis_17_1161
private theorem basis_17_1164 : octetBasin 131072 100 7 1007 4096 1615 6561=true := by decide
private theorem basis_17_1168 : octetBasin 131072 100 4 3055 32768 49571 531441=true := by decide
private theorem basis_17_1171 : octetBasin 131072 100 2 19439 131072 78823 531441=true := by decide
private theorem basis_17_1172 : octetBasin 131072 100 2 84975 131072 1033631 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=8830286) (by decide)
  apply octet_step (z:=8381875) (by decide)
  apply octet_step (z:=884026) (by decide)
  apply octet_step (z:=279713) (by decide)
  apply octet_step (z:=265511) (by decide)
  apply octet_step (z:=252029) (by decide)
  apply octet_step (z:=239233) (by decide)
  apply octet_step (z:=227087) (by decide)
  apply octet_step (z:=71852) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1170 : octetBasin 131072 100 3 19439 65536 157646 531441=true := octet_join (by decide) basis_17_1171 basis_17_1172
private theorem basis_17_1173 : octetBasin 131072 100 3 52207 65536 141122 177147=true := by decide
private theorem basis_17_1169 : octetBasin 131072 100 4 19439 32768 105097 177147=true := octet_join (by decide) basis_17_1170 basis_17_1173
private theorem basis_17_1167 : octetBasin 131072 100 5 3055 16384 33047 177147=true := octet_join (by decide) basis_17_1168 basis_17_1169
private theorem basis_17_1175 : octetBasin 131072 100 4 11247 32768 20270 59049=true := by decide
private theorem basis_17_1178 : octetBasin 131072 100 2 27631 131072 37346 177147=true := by decide
private theorem basis_17_1179 : octetBasin 131072 100 2 93167 131072 377759 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=3227192) (by decide)
  apply octet_step (z:=1021106) (by decide)
  apply octet_step (z:=107695) (by decide)
  apply octet_step (z:=102227) (by decide)
  apply octet_step (z:=291113) (by decide)
  apply octet_step (z:=828994) (by decide)
  apply octet_step (z:=262300) (by decide)
  apply octet_step (z:=248984) (by decide)
  apply octet_step (z:=26261) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1177 : octetBasin 131072 100 3 27631 65536 74692 177147=true := octet_join (by decide) basis_17_1178 basis_17_1179
private theorem basis_17_1181 : octetBasin 131072 100 2 60399 131072 734696 1594323=true := by decide
private theorem basis_17_1182 : octetBasin 131072 100 2 125935 131072 510619 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1454071) (by decide)
  apply octet_step (z:=1380233) (by decide)
  apply octet_step (z:=3930434) (by decide)
  apply octet_step (z:=1243615) (by decide)
  apply octet_step (z:=3541391) (by decide)
  apply octet_step (z:=3361556) (by decide)
  apply octet_step (z:=118180) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1180 : octetBasin 131072 100 3 60399 65536 489797 531441=true := octet_join (by decide) basis_17_1181 basis_17_1182
private theorem basis_17_1176 : octetBasin 131072 100 4 27631 32768 149384 177147=true := octet_join (by decide) basis_17_1177 basis_17_1180
private theorem basis_17_1174 : octetBasin 131072 100 5 11247 16384 40540 59049=true := octet_join (by decide) basis_17_1175 basis_17_1176
private theorem basis_17_1166 : octetBasin 131072 100 6 3055 8192 22031 59049=true := octet_join (by decide) basis_17_1167 basis_17_1174
private theorem basis_17_1185 : octetBasin 131072 100 4 7151 32768 12889 59049=true := by decide
private theorem basis_17_1188 : octetBasin 131072 100 2 23535 131072 95431 531441=true := by decide
private theorem basis_17_1189 : octetBasin 131072 100 2 89071 131072 1083455 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=3085310) (by decide)
  apply octet_step (z:=26357723) (by decide)
  apply octet_step (z:=25019246) (by decide)
  apply octet_step (z:=23748740) (by decide)
  apply octet_step (z:=7514252) (by decide)
  apply octet_step (z:=264173) (by decide)
  apply octet_step (z:=83587) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1187 : octetBasin 131072 100 3 23535 65536 190862 531441=true := octet_join (by decide) basis_17_1188 basis_17_1189
private theorem basis_17_1190 : octetBasin 131072 100 3 56303 65536 152194 177147=true := by decide
private theorem basis_17_1186 : octetBasin 131072 100 4 23535 32768 127241 177147=true := octet_join (by decide) basis_17_1187 basis_17_1190
private theorem basis_17_1184 : octetBasin 131072 100 5 7151 16384 25778 59049=true := octet_join (by decide) basis_17_1185 basis_17_1186
private theorem basis_17_1191 : octetBasin 131072 100 5 15343 16384 18434 19683=true := by decide
private theorem basis_17_1183 : octetBasin 131072 100 6 7151 8192 17185 19683=true := octet_join (by decide) basis_17_1184 basis_17_1191
private theorem basis_17_1165 : octetBasin 131072 100 7 3055 4096 14687 19683=true := octet_join (by decide) basis_17_1166 basis_17_1183
private theorem basis_17_1163 : octetBasin 131072 100 8 1007 2048 3230 6561=true := octet_join (by decide) basis_17_1164 basis_17_1165
private theorem basis_17_1192 : octetBasin 131072 100 8 2031 2048 2170 2187=true := by decide
private theorem basis_17_1162 : octetBasin 131072 100 9 1007 1024 2153 2187=true := octet_join (by decide) basis_17_1163 basis_17_1192
private theorem basis_17_1156 : octetBasin 131072 100 10 495 512 2119 2187=true := octet_join (by decide) basis_17_1157 basis_17_1162
private theorem basis_17_1074 : octetBasin 131072 100 11 239 256 2051 2187=true := octet_join (by decide) basis_17_1075 basis_17_1156
private theorem basis_17_970 : octetBasin 131072 100 12 111 128 638 729=true := octet_join (by decide) basis_17_971 basis_17_1074
private theorem basis_17_888 : octetBasin 131072 100 13 47 64 182 243=true := octet_join (by decide) basis_17_889 basis_17_970
private theorem basis_17_824 : octetBasin 131072 100 14 15 32 40 81=true := octet_join (by decide) basis_17_825 basis_17_888
private theorem basis_17_1200 : octetBasin 131072 100 7 31 4096 155 19683=true := by decide
private theorem basis_17_1202 : octetBasin 131072 100 6 2079 8192 1666 6561=true := by decide
private theorem basis_17_1205 : octetBasin 131072 100 4 6175 32768 3710 19683=true := by decide
private theorem basis_17_1208 : octetBasin 131072 100 2 22559 131072 91475 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=260495) (by decide)
  apply octet_step (z:=247268) (by decide)
  apply octet_step (z:=78239) (by decide)
  apply octet_step (z:=668402) (by decide)
  apply octet_step (z:=634463) (by decide)
  apply octet_step (z:=602245) (by decide)
  apply octet_step (z:=190556) (by decide)
  apply octet_step (z:=20098) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1209 : octetBasin 131072 100 2 88095 131072 119065 177147=true := by decide
private theorem basis_17_1207 : octetBasin 131072 100 3 22559 65536 60983 177147=true := octet_join (by decide) basis_17_1208 basis_17_1209
private theorem basis_17_1210 : octetBasin 131072 100 3 55327 65536 49852 59049=true := by decide
private theorem basis_17_1206 : octetBasin 131072 100 4 22559 32768 40655 59049=true := octet_join (by decide) basis_17_1207 basis_17_1210
private theorem basis_17_1204 : octetBasin 131072 100 5 6175 16384 7420 19683=true := octet_join (by decide) basis_17_1205 basis_17_1206
private theorem basis_17_1211 : octetBasin 131072 100 5 14367 16384 51785 59049=true := by decide
private theorem basis_17_1203 : octetBasin 131072 100 6 6175 8192 14840 19683=true := octet_join (by decide) basis_17_1204 basis_17_1211
private theorem basis_17_1201 : octetBasin 131072 100 7 2079 4096 3332 6561=true := octet_join (by decide) basis_17_1202 basis_17_1203
private theorem basis_17_1199 : octetBasin 131072 100 8 31 2048 103 6561=true := octet_join (by decide) basis_17_1200 basis_17_1201
private theorem basis_17_1218 : octetBasin 131072 100 2 1055 131072 38546 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=12197) (by decide)
  apply octet_step (z:=11582) (by decide)
  apply octet_step (z:=32987) (by decide)
  apply octet_step (z:=31313) (by decide)
  apply octet_step (z:=29726) (by decide)
  apply octet_step (z:=9406) (by decide)
  apply octet_step (z:=8930) (by decide)
  apply octet_step (z:=314) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1219 : octetBasin 131072 100 2 66591 131072 810010 1594323=true := by decide
private theorem basis_17_1217 : octetBasin 131072 100 3 1055 65536 25697 1594323=true := octet_join (by decide) basis_17_1218 basis_17_1219
private theorem basis_17_1220 : octetBasin 131072 100 3 33823 65536 274286 531441=true := by decide
private theorem basis_17_1216 : octetBasin 131072 100 4 1055 32768 17131 531441=true := octet_join (by decide) basis_17_1217 basis_17_1220
private theorem basis_17_1223 : octetBasin 131072 100 2 17439 131072 1909250 14348907=true := by decide
private theorem basis_17_1224 : octetBasin 131072 100 2 82975 131072 3027901 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=2874143) (by decide)
  apply octet_step (z:=8184574) (by decide)
  apply octet_step (z:=69920576) (by decide)
  apply octet_step (z:=819382) (by decide)
  apply octet_step (z:=777775) (by decide)
  apply octet_step (z:=2214839) (by decide)
  apply octet_step (z:=2102368) (by decide)
  apply octet_step (z:=73912) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1222 : octetBasin 131072 100 3 17439 65536 1272833 4782969=true := octet_join (by decide) basis_17_1223 basis_17_1224
private theorem basis_17_1226 : octetBasin 131072 100 2 50207 131072 1832159 4782969=true := by decide
private theorem basis_17_1227 : octetBasin 131072 100 2 115743 131072 1407881 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=4009166) (by decide)
  apply octet_step (z:=11416733) (by decide)
  apply octet_step (z:=10836980) (by decide)
  apply octet_step (z:=3428891) (by decide)
  apply octet_step (z:=29292920) (by decide)
  apply octet_step (z:=9268465) (by decide)
  apply octet_step (z:=977534) (by decide)
  apply octet_step (z:=2783686) (by decide)
  apply octet_step (z:=97864) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1225 : octetBasin 131072 100 3 50207 65536 1221439 1594323=true := octet_join (by decide) basis_17_1226 basis_17_1227
private theorem basis_17_1221 : octetBasin 131072 100 4 17439 32768 848555 1594323=true := octet_join (by decide) basis_17_1222 basis_17_1225
private theorem basis_17_1215 : octetBasin 131072 100 5 1055 16384 34262 531441=true := octet_join (by decide) basis_17_1216 basis_17_1221
private theorem basis_17_1228 : octetBasin 131072 100 5 9247 16384 99994 177147=true := by decide
private theorem basis_17_1214 : octetBasin 131072 100 6 1055 8192 22841 177147=true := octet_join (by decide) basis_17_1215 basis_17_1228
private theorem basis_17_1229 : octetBasin 131072 100 6 5151 8192 37138 59049=true := by decide
private theorem basis_17_1213 : octetBasin 131072 100 7 1055 4096 15227 59049=true := octet_join (by decide) basis_17_1214 basis_17_1229
private theorem basis_17_1230 : octetBasin 131072 100 7 3103 4096 14917 19683=true := by decide
private theorem basis_17_1212 : octetBasin 131072 100 8 1055 2048 10151 19683=true := octet_join (by decide) basis_17_1213 basis_17_1230
private theorem basis_17_1198 : octetBasin 131072 100 9 31 1024 206 6561=true := octet_join (by decide) basis_17_1199 basis_17_1212
private theorem basis_17_1232 : octetBasin 131072 100 8 543 2048 581 2187=true := by decide
private theorem basis_17_1234 : octetBasin 131072 100 7 1567 4096 2512 6561=true := by decide
private theorem basis_17_1236 : octetBasin 131072 100 6 3615 8192 8689 19683=true := by decide
private theorem basis_17_1239 : octetBasin 131072 100 4 7711 32768 13898 59049=true := by decide
private theorem basis_17_1242 : octetBasin 131072 100 2 24095 131072 32567 177147=true := by decide
private theorem basis_17_1243 : octetBasin 131072 100 2 89631 131072 363422 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=344969) (by decide)
  apply octet_step (z:=982358) (by decide)
  apply octet_step (z:=310825) (by decide)
  apply octet_step (z:=885127) (by decide)
  apply octet_step (z:=280060) (by decide)
  apply octet_step (z:=797525) (by decide)
  apply octet_step (z:=9346) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1241 : octetBasin 131072 100 3 24095 65536 65134 177147=true := octet_join (by decide) basis_17_1242 basis_17_1243
private theorem basis_17_1244 : octetBasin 131072 100 3 56863 65536 461123 531441=true := by decide
private theorem basis_17_1240 : octetBasin 131072 100 4 24095 32768 130268 177147=true := octet_join (by decide) basis_17_1241 basis_17_1244
private theorem basis_17_1238 : octetBasin 131072 100 5 7711 16384 27796 59049=true := octet_join (by decide) basis_17_1239 basis_17_1240
private theorem basis_17_1245 : octetBasin 131072 100 5 15903 16384 171962 177147=true := by decide
private theorem basis_17_1237 : octetBasin 131072 100 6 7711 8192 55592 59049=true := octet_join (by decide) basis_17_1238 basis_17_1245
private theorem basis_17_1235 : octetBasin 131072 100 7 3615 4096 17378 19683=true := octet_join (by decide) basis_17_1236 basis_17_1237
private theorem basis_17_1233 : octetBasin 131072 100 8 1567 2048 5024 6561=true := octet_join (by decide) basis_17_1234 basis_17_1235
private theorem basis_17_1231 : octetBasin 131072 100 9 543 1024 1162 2187=true := octet_join (by decide) basis_17_1232 basis_17_1233
private theorem basis_17_1197 : octetBasin 131072 100 10 31 512 137 2187=true := octet_join (by decide) basis_17_1198 basis_17_1231
private theorem basis_17_1247 : octetBasin 131072 100 9 287 1024 205 729=true := by decide
private theorem basis_17_1250 : octetBasin 131072 100 7 799 4096 1282 6561=true := by decide
private theorem basis_17_1252 : octetBasin 131072 100 6 2847 8192 6844 19683=true := by decide
private theorem basis_17_1255 : octetBasin 131072 100 4 6943 32768 37543 177147=true := by decide
private theorem basis_17_1257 : octetBasin 131072 100 3 23327 65536 189175 531441=true := by decide
private theorem basis_17_1259 : octetBasin 131072 100 2 56095 131072 2047031 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=5829245) (by decide)
  apply octet_step (z:=5533231) (by decide)
  apply octet_step (z:=15756743) (by decide)
  apply octet_step (z:=14956597) (by decide)
  apply octet_step (z:=525818) (by decide)
  apply octet_step (z:=499121) (by decide)
  apply octet_step (z:=52642) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1260 : octetBasin 131072 100 2 121631 131072 1479505 1594323=true := by decide
private theorem basis_17_1258 : octetBasin 131072 100 3 56095 65536 1364687 1594323=true := octet_join (by decide) basis_17_1259 basis_17_1260
private theorem basis_17_1256 : octetBasin 131072 100 4 23327 32768 378350 531441=true := octet_join (by decide) basis_17_1257 basis_17_1258
private theorem basis_17_1254 : octetBasin 131072 100 5 6943 16384 75086 177147=true := octet_join (by decide) basis_17_1255 basis_17_1256
private theorem basis_17_1261 : octetBasin 131072 100 5 15135 16384 54553 59049=true := by decide
private theorem basis_17_1253 : octetBasin 131072 100 6 6943 8192 50057 59049=true := octet_join (by decide) basis_17_1254 basis_17_1261
private theorem basis_17_1251 : octetBasin 131072 100 7 2847 4096 13688 19683=true := octet_join (by decide) basis_17_1252 basis_17_1253
private theorem basis_17_1249 : octetBasin 131072 100 8 799 2048 2564 6561=true := octet_join (by decide) basis_17_1250 basis_17_1251
private theorem basis_17_1263 : octetBasin 131072 100 7 1823 4096 974 2187=true := by decide
private theorem basis_17_1267 : octetBasin 131072 100 4 3871 32768 6979 59049=true := by decide
private theorem basis_17_1270 : octetBasin 131072 100 2 20255 131072 246401 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=233891) (by decide)
  apply octet_step (z:=74006) (by decide)
  apply octet_step (z:=23417) (by decide)
  apply octet_step (z:=66689) (by decide)
  apply octet_step (z:=63305) (by decide)
  apply octet_step (z:=60092) (by decide)
  apply octet_step (z:=57044) (by decide)
  apply octet_step (z:=2006) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1271 : octetBasin 131072 100 2 85791 131072 347854 531441=true := by decide
private theorem basis_17_1269 : octetBasin 131072 100 3 20255 65536 164267 531441=true := octet_join (by decide) basis_17_1270 basis_17_1271
private theorem basis_17_1272 : octetBasin 131072 100 3 53023 65536 143329 177147=true := by decide
private theorem basis_17_1268 : octetBasin 131072 100 4 20255 32768 109511 177147=true := octet_join (by decide) basis_17_1269 basis_17_1272
private theorem basis_17_1266 : octetBasin 131072 100 5 3871 16384 13958 59049=true := octet_join (by decide) basis_17_1267 basis_17_1268
private theorem basis_17_1273 : octetBasin 131072 100 5 12063 16384 14494 19683=true := by decide
private theorem basis_17_1265 : octetBasin 131072 100 6 3871 8192 9305 19683=true := octet_join (by decide) basis_17_1266 basis_17_1273
private theorem basis_17_1274 : octetBasin 131072 100 6 7967 8192 6382 6561=true := by decide
private theorem basis_17_1264 : octetBasin 131072 100 7 3871 4096 6203 6561=true := octet_join (by decide) basis_17_1265 basis_17_1274
private theorem basis_17_1262 : octetBasin 131072 100 8 1823 2048 1948 2187=true := octet_join (by decide) basis_17_1263 basis_17_1264
private theorem basis_17_1248 : octetBasin 131072 100 9 799 1024 1709 2187=true := octet_join (by decide) basis_17_1249 basis_17_1262
private theorem basis_17_1246 : octetBasin 131072 100 10 287 512 410 729=true := octet_join (by decide) basis_17_1247 basis_17_1248
private theorem basis_17_1196 : octetBasin 131072 100 11 31 256 91 729=true := octet_join (by decide) basis_17_1197 basis_17_1246
private theorem basis_17_1280 : octetBasin 131072 100 6 159 8192 1154 59049=true := by decide
private theorem basis_17_1285 : octetBasin 131072 100 2 4255 131072 17257 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=16382) (by decide)
  apply octet_step (z:=139967) (by decide)
  apply octet_step (z:=1195742) (by decide)
  apply octet_step (z:=3405068) (by decide)
  apply octet_step (z:=359129) (by decide)
  apply octet_step (z:=37877) (by decide)
  apply octet_step (z:=11987) (by decide)
  apply octet_step (z:=11380) (by decide)
  apply octet_step (z:=1201) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1286 : octetBasin 131072 100 2 69791 131072 848933 1594323=true := by decide
private theorem basis_17_1284 : octetBasin 131072 100 3 4255 65536 34514 531441=true := octet_join (by decide) basis_17_1285 basis_17_1286
private theorem basis_17_1287 : octetBasin 131072 100 3 37023 65536 100078 177147=true := by decide
private theorem basis_17_1283 : octetBasin 131072 100 4 4255 32768 23009 177147=true := octet_join (by decide) basis_17_1284 basis_17_1287
private theorem basis_17_1288 : octetBasin 131072 100 4 20639 32768 334748 531441=true := by decide
private theorem basis_17_1282 : octetBasin 131072 100 5 4255 16384 46018 177147=true := octet_join (by decide) basis_17_1283 basis_17_1288
private theorem basis_17_1289 : octetBasin 131072 100 5 12447 16384 403775 531441=true := by decide
private theorem basis_17_1281 : octetBasin 131072 100 6 4255 8192 92036 177147=true := octet_join (by decide) basis_17_1282 basis_17_1289
private theorem basis_17_1279 : octetBasin 131072 100 7 159 4096 2308 59049=true := octet_join (by decide) basis_17_1280 basis_17_1281
private theorem basis_17_1293 : octetBasin 131072 100 4 2207 32768 35812 531441=true := by decide
private theorem basis_17_1295 : octetBasin 131072 100 3 18591 65536 452299 1594323=true := by decide
private theorem basis_17_1297 : octetBasin 131072 100 2 51359 131072 1874191 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=593006) (by decide)
  apply octet_step (z:=562895) (by decide)
  apply octet_step (z:=1602935) (by decide)
  apply octet_step (z:=507179) (by decide)
  apply octet_step (z:=160475) (by decide)
  apply octet_step (z:=152327) (by decide)
  apply octet_step (z:=144593) (by decide)
  apply octet_step (z:=45751) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1298 : octetBasin 131072 100 2 116895 131072 12797027 14348907=true := by decide
private theorem basis_17_1296 : octetBasin 131072 100 3 51359 65536 3748382 4782969=true := octet_join (by decide) basis_17_1297 basis_17_1298
private theorem basis_17_1294 : octetBasin 131072 100 4 18591 32768 904598 1594323=true := octet_join (by decide) basis_17_1295 basis_17_1296
private theorem basis_17_1292 : octetBasin 131072 100 5 2207 16384 71624 531441=true := octet_join (by decide) basis_17_1293 basis_17_1294
private theorem basis_17_1299 : octetBasin 131072 100 5 10399 16384 112448 177147=true := by decide
private theorem basis_17_1291 : octetBasin 131072 100 6 2207 8192 47749 177147=true := octet_join (by decide) basis_17_1292 basis_17_1299
private theorem basis_17_1302 : octetBasin 131072 100 4 6303 32768 102242 531441=true := by decide
private theorem basis_17_1304 : octetBasin 131072 100 3 22687 65536 551944 1594323=true := by decide
private theorem basis_17_1306 : octetBasin 131072 100 2 55455 131072 6070976 14348907=true := by decide
private theorem basis_17_1307 : octetBasin 131072 100 2 120991 131072 4415143 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=12572813) (by decide)
  apply octet_step (z:=442013) (by decide)
  apply octet_step (z:=419570) (by decide)
  apply octet_step (z:=398267) (by decide)
  apply octet_step (z:=378044) (by decide)
  apply octet_step (z:=358850) (by decide)
  apply octet_step (z:=340631) (by decide)
  apply octet_step (z:=35926) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1305 : octetBasin 131072 100 3 55455 65536 4047317 4782969=true := octet_join (by decide) basis_17_1306 basis_17_1307
private theorem basis_17_1303 : octetBasin 131072 100 4 22687 32768 1103888 1594323=true := octet_join (by decide) basis_17_1304 basis_17_1305
private theorem basis_17_1301 : octetBasin 131072 100 5 6303 16384 204484 531441=true := octet_join (by decide) basis_17_1302 basis_17_1303
private theorem basis_17_1309 : octetBasin 131072 100 4 14495 32768 705307 1594323=true := by decide
private theorem basis_17_1311 : octetBasin 131072 100 3 30879 65536 2253703 4782969=true := by decide
private theorem basis_17_1313 : octetBasin 131072 100 2 63647 131072 20903345 43046721=true := by decide
private theorem basis_17_1314 : octetBasin 131072 100 2 129183 131072 14142235 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=120816683) (by decide)
  apply octet_step (z:=38227154) (by decide)
  apply octet_step (z:=36285934) (by decide)
  apply octet_step (z:=11481097) (by decide)
  apply octet_step (z:=10898074) (by decide)
  apply octet_step (z:=1149407) (by decide)
  apply octet_step (z:=3273119) (by decide)
  apply octet_step (z:=27962162) (by decide)
  apply octet_step (z:=8847404) (by decide)
  apply octet_step (z:=933125) (by decide)
  apply octet_step (z:=98416) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1312 : octetBasin 131072 100 3 63647 65536 13935563 14348907=true := octet_join (by decide) basis_17_1313 basis_17_1314
private theorem basis_17_1310 : octetBasin 131072 100 4 30879 32768 4507406 4782969=true := octet_join (by decide) basis_17_1311 basis_17_1312
private theorem basis_17_1308 : octetBasin 131072 100 5 14495 16384 1410614 1594323=true := octet_join (by decide) basis_17_1309 basis_17_1310
private theorem basis_17_1300 : octetBasin 131072 100 6 6303 8192 408968 531441=true := octet_join (by decide) basis_17_1301 basis_17_1308
private theorem basis_17_1290 : octetBasin 131072 100 7 2207 4096 95498 177147=true := octet_join (by decide) basis_17_1291 basis_17_1300
private theorem basis_17_1278 : octetBasin 131072 100 8 159 2048 4616 59049=true := octet_join (by decide) basis_17_1279 basis_17_1290
private theorem basis_17_1317 : octetBasin 131072 100 6 1183 8192 2845 19683=true := by decide
private theorem basis_17_1322 : octetBasin 131072 100 2 5279 131072 21410 531441=true := by decide
private theorem basis_17_1323 : octetBasin 131072 100 2 70815 131072 95710 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=272555) (by decide)
  apply octet_step (z:=258716) (by decide)
  apply octet_step (z:=245582) (by decide)
  apply octet_step (z:=233113) (by decide)
  apply octet_step (z:=73759) (by decide)
  apply octet_step (z:=210043) (by decide)
  apply octet_step (z:=199378) (by decide)
  apply octet_step (z:=189256) (by decide)
  apply octet_step (z:=59885) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1321 : octetBasin 131072 100 3 5279 65536 14273 177147=true := octet_join (by decide) basis_17_1322 basis_17_1323
private theorem basis_17_1324 : octetBasin 131072 100 3 38047 65536 34282 59049=true := by decide
private theorem basis_17_1320 : octetBasin 131072 100 4 5279 32768 9515 59049=true := octet_join (by decide) basis_17_1321 basis_17_1324
private theorem basis_17_1325 : octetBasin 131072 100 4 21663 32768 117119 177147=true := by decide
private theorem basis_17_1319 : octetBasin 131072 100 5 5279 16384 19030 59049=true := octet_join (by decide) basis_17_1320 basis_17_1325
private theorem basis_17_1326 : octetBasin 131072 100 5 13471 16384 145664 177147=true := by decide
private theorem basis_17_1318 : octetBasin 131072 100 6 5279 8192 38060 59049=true := octet_join (by decide) basis_17_1319 basis_17_1326
private theorem basis_17_1316 : octetBasin 131072 100 7 1183 4096 5690 19683=true := octet_join (by decide) basis_17_1317 basis_17_1318
private theorem basis_17_1328 : octetBasin 131072 100 6 3231 8192 69893 177147=true := by decide
private theorem basis_17_1330 : octetBasin 131072 100 5 7327 16384 26411 59049=true := by decide
private theorem basis_17_1332 : octetBasin 131072 100 4 15519 32768 251711 531441=true := by decide
private theorem basis_17_1335 : octetBasin 131072 100 2 31903 131072 129358 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=122791) (by decide)
  apply octet_step (z:=349670) (by decide)
  apply octet_step (z:=110639) (by decide)
  apply octet_step (z:=315065) (by decide)
  apply octet_step (z:=99689) (by decide)
  apply octet_step (z:=94628) (by decide)
  apply octet_step (z:=89828) (by decide)
  apply octet_step (z:=28424) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1336 : octetBasin 131072 100 2 97439 131072 1185236 1594323=true := by decide
private theorem basis_17_1334 : octetBasin 131072 100 3 31903 65536 258716 531441=true := octet_join (by decide) basis_17_1335 basis_17_1336
private theorem basis_17_1337 : octetBasin 131072 100 3 64671 65536 174812 177147=true := by decide
private theorem basis_17_1333 : octetBasin 131072 100 4 31903 32768 172477 177147=true := octet_join (by decide) basis_17_1334 basis_17_1337
private theorem basis_17_1331 : octetBasin 131072 100 5 15519 16384 167807 177147=true := octet_join (by decide) basis_17_1332 basis_17_1333
private theorem basis_17_1329 : octetBasin 131072 100 6 7327 8192 52822 59049=true := octet_join (by decide) basis_17_1330 basis_17_1331
private theorem basis_17_1327 : octetBasin 131072 100 7 3231 4096 46595 59049=true := octet_join (by decide) basis_17_1328 basis_17_1329
private theorem basis_17_1315 : octetBasin 131072 100 8 1183 2048 11380 19683=true := octet_join (by decide) basis_17_1316 basis_17_1327
private theorem basis_17_1277 : octetBasin 131072 100 9 159 1024 3077 19683=true := octet_join (by decide) basis_17_1278 basis_17_1315
private theorem basis_17_1341 : octetBasin 131072 100 6 671 8192 1615 19683=true := by decide
private theorem basis_17_1343 : octetBasin 131072 100 5 4767 16384 17185 59049=true := by decide
private theorem basis_17_1345 : octetBasin 131072 100 4 12959 32768 210194 531441=true := by decide
private theorem basis_17_1347 : octetBasin 131072 100 3 29343 65536 79319 177147=true := by decide
private theorem basis_17_1349 : octetBasin 131072 100 2 62111 131072 251839 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=2151461) (by decide)
  apply octet_step (z:=680737) (by decide)
  apply octet_step (z:=215390) (by decide)
  apply octet_step (z:=204454) (by decide)
  apply octet_step (z:=194075) (by decide)
  apply octet_step (z:=1657988) (by decide)
  apply octet_step (z:=524600) (by decide)
  apply octet_step (z:=165989) (by decide)
  apply octet_step (z:=17507) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1350 : octetBasin 131072 100 2 127647 131072 1552679 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1473833) (by decide)
  apply octet_step (z:=4196974) (by decide)
  apply octet_step (z:=3983849) (by decide)
  apply octet_step (z:=11344637) (by decide)
  apply octet_step (z:=32305634) (by decide)
  apply octet_step (z:=1135745) (by decide)
  apply octet_step (z:=1078073) (by decide)
  apply octet_step (z:=1023329) (by decide)
  apply octet_step (z:=971365) (by decide)
  apply octet_step (z:=102449) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1348 : octetBasin 131072 100 3 62111 65536 503678 531441=true := octet_join (by decide) basis_17_1349 basis_17_1350
private theorem basis_17_1346 : octetBasin 131072 100 4 29343 32768 158638 177147=true := octet_join (by decide) basis_17_1347 basis_17_1348
private theorem basis_17_1344 : octetBasin 131072 100 5 12959 16384 140129 177147=true := octet_join (by decide) basis_17_1345 basis_17_1346
private theorem basis_17_1342 : octetBasin 131072 100 6 4767 8192 34370 59049=true := octet_join (by decide) basis_17_1343 basis_17_1344
private theorem basis_17_1340 : octetBasin 131072 100 7 671 4096 3230 19683=true := octet_join (by decide) basis_17_1341 basis_17_1342
private theorem basis_17_1351 : octetBasin 131072 100 7 2719 4096 4357 6561=true := by decide
private theorem basis_17_1339 : octetBasin 131072 100 8 671 2048 2153 6561=true := octet_join (by decide) basis_17_1340 basis_17_1351
private theorem basis_17_1357 : octetBasin 131072 100 3 1695 65536 4585 177147=true := by decide
private theorem basis_17_1359 : octetBasin 131072 100 2 34463 131072 139738 531441=true := by decide
private theorem basis_17_1360 : octetBasin 131072 100 2 99999 131072 1216376 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=384871) (by decide)
  apply octet_step (z:=3287951) (by decide)
  apply octet_step (z:=3120986) (by decide)
  apply octet_step (z:=329167) (by decide)
  apply octet_step (z:=937358) (by decide)
  apply octet_step (z:=889760) (by decide)
  apply octet_step (z:=10427) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1358 : octetBasin 131072 100 3 34463 65536 279476 531441=true := octet_join (by decide) basis_17_1359 basis_17_1360
private theorem basis_17_1356 : octetBasin 131072 100 4 1695 32768 9170 177147=true := octet_join (by decide) basis_17_1357 basis_17_1358
private theorem basis_17_1361 : octetBasin 131072 100 4 18079 32768 32581 59049=true := by decide
private theorem basis_17_1355 : octetBasin 131072 100 5 1695 16384 6113 59049=true := octet_join (by decide) basis_17_1356 basis_17_1361
private theorem basis_17_1362 : octetBasin 131072 100 5 9887 16384 106913 177147=true := by decide
private theorem basis_17_1354 : octetBasin 131072 100 6 1695 8192 12226 59049=true := octet_join (by decide) basis_17_1355 basis_17_1362
private theorem basis_17_1363 : octetBasin 131072 100 6 5791 8192 125252 177147=true := by decide
private theorem basis_17_1353 : octetBasin 131072 100 7 1695 4096 24452 59049=true := octet_join (by decide) basis_17_1354 basis_17_1363
private theorem basis_17_1365 : octetBasin 131072 100 6 3743 8192 8996 19683=true := by decide
private theorem basis_17_1367 : octetBasin 131072 100 5 7839 16384 84770 177147=true := by decide
private theorem basis_17_1370 : octetBasin 131072 100 3 16031 65536 43336 177147=true := by decide
private theorem basis_17_1372 : octetBasin 131072 100 2 48799 131072 593594 1594323=true := by decide
private theorem basis_17_1373 : octetBasin 131072 100 2 114335 131072 463585 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1320137) (by decide)
  apply octet_step (z:=417700) (by decide)
  apply octet_step (z:=396494) (by decide)
  apply octet_step (z:=1129085) (by decide)
  apply octet_step (z:=1071751) (by decide)
  apply octet_step (z:=339109) (by decide)
  apply octet_step (z:=321893) (by decide)
  apply octet_step (z:=33950) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1371 : octetBasin 131072 100 3 48799 65536 395729 531441=true := octet_join (by decide) basis_17_1372 basis_17_1373
private theorem basis_17_1369 : octetBasin 131072 100 4 16031 32768 86672 177147=true := octet_join (by decide) basis_17_1370 basis_17_1371
private theorem basis_17_1374 : octetBasin 131072 100 4 32415 32768 58415 59049=true := by decide
private theorem basis_17_1368 : octetBasin 131072 100 5 16031 16384 57781 59049=true := octet_join (by decide) basis_17_1369 basis_17_1374
private theorem basis_17_1366 : octetBasin 131072 100 6 7839 8192 56513 59049=true := octet_join (by decide) basis_17_1367 basis_17_1368
private theorem basis_17_1364 : octetBasin 131072 100 7 3743 4096 17992 19683=true := octet_join (by decide) basis_17_1365 basis_17_1366
private theorem basis_17_1352 : octetBasin 131072 100 8 1695 2048 16301 19683=true := octet_join (by decide) basis_17_1353 basis_17_1364
private theorem basis_17_1338 : octetBasin 131072 100 9 671 1024 4306 6561=true := octet_join (by decide) basis_17_1339 basis_17_1352
private theorem basis_17_1276 : octetBasin 131072 100 10 159 512 2051 6561=true := octet_join (by decide) basis_17_1277 basis_17_1338
private theorem basis_17_1379 : octetBasin 131072 100 6 415 8192 1000 19683=true := by decide
private theorem basis_17_1382 : octetBasin 131072 100 4 4511 32768 24394 177147=true := by decide
private theorem basis_17_1385 : octetBasin 131072 100 2 20895 131072 762533 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=723815) (by decide)
  apply octet_step (z:=6183539) (by decide)
  apply octet_step (z:=1956511) (by decide)
  apply octet_step (z:=16714421) (by decide)
  apply octet_step (z:=1762850) (by decide)
  apply octet_step (z:=185926) (by decide)
  apply octet_step (z:=19610) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1386 : octetBasin 131072 100 2 86431 131072 1051339 1594323=true := by decide
private theorem basis_17_1384 : octetBasin 131072 100 3 20895 65536 508355 1594323=true := octet_join (by decide) basis_17_1385 basis_17_1386
private theorem basis_17_1387 : octetBasin 131072 100 3 53663 65536 435172 531441=true := by decide
private theorem basis_17_1383 : octetBasin 131072 100 4 20895 32768 338903 531441=true := octet_join (by decide) basis_17_1384 basis_17_1387
private theorem basis_17_1381 : octetBasin 131072 100 5 4511 16384 48788 177147=true := octet_join (by decide) basis_17_1382 basis_17_1383
private theorem basis_17_1391 : octetBasin 131072 100 2 12703 131072 51511 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=146690) (by decide)
  apply octet_step (z:=46415) (by decide)
  apply octet_step (z:=44059) (by decide)
  apply octet_step (z:=376406) (by decide)
  apply octet_step (z:=119098) (by decide)
  apply octet_step (z:=37685) (by decide)
  apply octet_step (z:=1325) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1392 : octetBasin 131072 100 2 78239 131072 951695 1594323=true := by decide
private theorem basis_17_1390 : octetBasin 131072 100 3 12703 65536 103022 531441=true := octet_join (by decide) basis_17_1391 basis_17_1392
private theorem basis_17_1393 : octetBasin 131072 100 3 45471 65536 122914 177147=true := by decide
private theorem basis_17_1389 : octetBasin 131072 100 4 12703 32768 68681 177147=true := octet_join (by decide) basis_17_1390 basis_17_1393
private theorem basis_17_1395 : octetBasin 131072 100 3 29087 65536 26209 59049=true := by decide
private theorem basis_17_1397 : octetBasin 131072 100 2 61855 131072 250802 531441=true := by decide
private theorem basis_17_1398 : octetBasin 131072 100 2 127391 131072 172174 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=163433) (by decide)
  apply octet_step (z:=155135) (by decide)
  apply octet_step (z:=3975965) (by decide)
  apply octet_step (z:=1258021) (by decide)
  apply octet_step (z:=398047) (by decide)
  apply octet_step (z:=1133504) (by decide)
  apply octet_step (z:=39851) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1396 : octetBasin 131072 100 3 61855 65536 167201 177147=true := octet_join (by decide) basis_17_1397 basis_17_1398
private theorem basis_17_1394 : octetBasin 131072 100 4 29087 32768 52418 59049=true := octet_join (by decide) basis_17_1395 basis_17_1396
private theorem basis_17_1388 : octetBasin 131072 100 5 12703 16384 45787 59049=true := octet_join (by decide) basis_17_1389 basis_17_1394
private theorem basis_17_1380 : octetBasin 131072 100 6 4511 8192 32525 59049=true := octet_join (by decide) basis_17_1381 basis_17_1388
private theorem basis_17_1378 : octetBasin 131072 100 7 415 4096 2000 19683=true := octet_join (by decide) basis_17_1379 basis_17_1380
private theorem basis_17_1402 : octetBasin 131072 100 4 2463 32768 4441 59049=true := by decide
private theorem basis_17_1405 : octetBasin 131072 100 2 18847 131072 76423 531441=true := by decide
private theorem basis_17_1406 : octetBasin 131072 100 2 84383 131072 1026431 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=8768776) (by decide)
  apply octet_step (z:=924833) (by decide)
  apply octet_step (z:=877871) (by decide)
  apply octet_step (z:=2499878) (by decide)
  apply octet_step (z:=790978) (by decide)
  apply octet_step (z:=750815) (by decide)
  apply octet_step (z:=2138066) (by decide)
  apply octet_step (z:=2029495) (by decide)
  apply octet_step (z:=1926436) (by decide)
  apply octet_step (z:=609538) (by decide)
  apply octet_step (z:=192863) (by decide)
  apply octet_step (z:=183070) (by decide)
  apply octet_step (z:=57925) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1404 : octetBasin 131072 100 3 18847 65536 152846 531441=true := octet_join (by decide) basis_17_1405 basis_17_1406
private theorem basis_17_1407 : octetBasin 131072 100 3 51615 65536 139522 177147=true := by decide
private theorem basis_17_1403 : octetBasin 131072 100 4 18847 32768 101897 177147=true := octet_join (by decide) basis_17_1404 basis_17_1407
private theorem basis_17_1401 : octetBasin 131072 100 5 2463 16384 8882 59049=true := octet_join (by decide) basis_17_1402 basis_17_1403
private theorem basis_17_1408 : octetBasin 131072 100 5 10655 16384 12802 19683=true := by decide
private theorem basis_17_1400 : octetBasin 131072 100 6 2463 8192 5921 19683=true := octet_join (by decide) basis_17_1401 basis_17_1408
private theorem basis_17_1409 : octetBasin 131072 100 6 6559 8192 5254 6561=true := by decide
private theorem basis_17_1399 : octetBasin 131072 100 7 2463 4096 3947 6561=true := octet_join (by decide) basis_17_1400 basis_17_1409
private theorem basis_17_1377 : octetBasin 131072 100 8 415 2048 1333 6561=true := octet_join (by decide) basis_17_1378 basis_17_1399
private theorem basis_17_1415 : octetBasin 131072 100 3 1439 65536 3893 177147=true := by decide
private theorem basis_17_1417 : octetBasin 131072 100 2 34207 131072 138700 531441=true := by decide
private theorem basis_17_1418 : octetBasin 131072 100 2 99743 131072 1213262 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1151653) (by decide)
  apply octet_step (z:=1093175) (by decide)
  apply octet_step (z:=3112991) (by decide)
  apply octet_step (z:=8864731) (by decide)
  apply octet_step (z:=8414570) (by decide)
  apply octet_step (z:=295825) (by decide)
  apply octet_step (z:=93602) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1416 : octetBasin 131072 100 3 34207 65536 277400 531441=true := octet_join (by decide) basis_17_1417 basis_17_1418
private theorem basis_17_1414 : octetBasin 131072 100 4 1439 32768 7786 177147=true := octet_join (by decide) basis_17_1415 basis_17_1416
private theorem basis_17_1419 : octetBasin 131072 100 4 17823 32768 289079 531441=true := by decide
private theorem basis_17_1413 : octetBasin 131072 100 5 1439 16384 15572 177147=true := octet_join (by decide) basis_17_1414 basis_17_1419
private theorem basis_17_1423 : octetBasin 131072 100 2 9631 131072 39055 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=37073) (by decide)
  apply octet_step (z:=11731) (by decide)
  apply octet_step (z:=11137) (by decide)
  apply octet_step (z:=10574) (by decide)
  apply octet_step (z:=10039) (by decide)
  apply octet_step (z:=28592) (by decide)
  apply octet_step (z:=3017) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1424 : octetBasin 131072 100 2 75167 131072 914327 1594323=true := by decide
private theorem basis_17_1422 : octetBasin 131072 100 3 9631 65536 78110 531441=true := octet_join (by decide) basis_17_1423 basis_17_1424
private theorem basis_17_1425 : octetBasin 131072 100 3 42399 65536 114610 177147=true := by decide
private theorem basis_17_1421 : octetBasin 131072 100 4 9631 32768 52073 177147=true := octet_join (by decide) basis_17_1422 basis_17_1425
private theorem basis_17_1426 : octetBasin 131072 100 4 26015 32768 46882 59049=true := by decide
private theorem basis_17_1420 : octetBasin 131072 100 5 9631 16384 34715 59049=true := octet_join (by decide) basis_17_1421 basis_17_1426
private theorem basis_17_1412 : octetBasin 131072 100 6 1439 8192 10381 59049=true := octet_join (by decide) basis_17_1413 basis_17_1420
private theorem basis_17_1427 : octetBasin 131072 100 6 5535 8192 119717 177147=true := by decide
private theorem basis_17_1411 : octetBasin 131072 100 7 1439 4096 20762 59049=true := octet_join (by decide) basis_17_1412 basis_17_1427
private theorem basis_17_1428 : octetBasin 131072 100 7 3487 4096 16762 19683=true := by decide
private theorem basis_17_1410 : octetBasin 131072 100 8 1439 2048 13841 19683=true := octet_join (by decide) basis_17_1411 basis_17_1428
private theorem basis_17_1376 : octetBasin 131072 100 9 415 1024 2666 6561=true := octet_join (by decide) basis_17_1377 basis_17_1410
private theorem basis_17_1430 : octetBasin 131072 100 8 927 2048 991 2187=true := by decide
private theorem basis_17_1432 : octetBasin 131072 100 7 1951 4096 3127 6561=true := by decide
private theorem basis_17_1438 : octetBasin 131072 100 2 3999 131072 16220 531441=true := by decide
private theorem basis_17_1439 : octetBasin 131072 100 2 69535 131072 845822 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=7225847) (by decide)
  apply octet_step (z:=6858911) (by decide)
  apply octet_step (z:=58595471) (by decide)
  apply octet_step (z:=55619921) (by decide)
  apply octet_step (z:=52795475) (by decide)
  apply octet_step (z:=150343370) (by decide)
  apply octet_step (z:=15856528) (by decide)
  apply octet_step (z:=1672370) (by decide)
  apply octet_step (z:=176383) (by decide)
  apply octet_step (z:=4520528) (by decide)
  apply octet_step (z:=52975) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1437 : octetBasin 131072 100 3 3999 65536 32440 531441=true := octet_join (by decide) basis_17_1438 basis_17_1439
private theorem basis_17_1440 : octetBasin 131072 100 3 36767 65536 894482 1594323=true := by decide
private theorem basis_17_1436 : octetBasin 131072 100 4 3999 32768 64880 531441=true := octet_join (by decide) basis_17_1437 basis_17_1440
private theorem basis_17_1443 : octetBasin 131072 100 2 20383 131072 27550 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=26153) (by decide)
  apply octet_step (z:=74479) (by decide)
  apply octet_step (z:=636281) (by decide)
  apply octet_step (z:=1811915) (by decide)
  apply octet_step (z:=573302) (by decide)
  apply octet_step (z:=181397) (by decide)
  apply octet_step (z:=19133) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1444 : octetBasin 131072 100 2 85919 131072 348371 531441=true := by decide
private theorem basis_17_1442 : octetBasin 131072 100 3 20383 65536 55100 177147=true := octet_join (by decide) basis_17_1443 basis_17_1444
private theorem basis_17_1445 : octetBasin 131072 100 3 53151 65536 431021 531441=true := by decide
private theorem basis_17_1441 : octetBasin 131072 100 4 20383 32768 110200 177147=true := octet_join (by decide) basis_17_1442 basis_17_1445
private theorem basis_17_1435 : octetBasin 131072 100 5 3999 16384 43253 177147=true := octet_join (by decide) basis_17_1436 basis_17_1441
private theorem basis_17_1446 : octetBasin 131072 100 5 12191 16384 43942 59049=true := by decide
private theorem basis_17_1434 : octetBasin 131072 100 6 3999 8192 28835 59049=true := octet_join (by decide) basis_17_1435 basis_17_1446
private theorem basis_17_1447 : octetBasin 131072 100 6 8095 8192 19453 19683=true := by decide
private theorem basis_17_1433 : octetBasin 131072 100 7 3999 4096 19223 19683=true := octet_join (by decide) basis_17_1434 basis_17_1447
private theorem basis_17_1431 : octetBasin 131072 100 8 1951 2048 6254 6561=true := octet_join (by decide) basis_17_1432 basis_17_1433
private theorem basis_17_1429 : octetBasin 131072 100 9 927 1024 1982 2187=true := octet_join (by decide) basis_17_1430 basis_17_1431
private theorem basis_17_1375 : octetBasin 131072 100 10 415 512 1777 2187=true := octet_join (by decide) basis_17_1376 basis_17_1429
private theorem basis_17_1275 : octetBasin 131072 100 11 159 256 1367 2187=true := octet_join (by decide) basis_17_1276 basis_17_1375
private theorem basis_17_1195 : octetBasin 131072 100 12 31 128 182 729=true := octet_join (by decide) basis_17_1196 basis_17_1275
private theorem basis_17_1449 : octetBasin 131072 100 11 95 256 91 243=true := by decide
private theorem basis_17_1456 : octetBasin 131072 100 5 223 16384 2429 177147=true := by decide
private theorem basis_17_1458 : octetBasin 131072 100 4 8415 32768 15167 59049=true := by decide
private theorem basis_17_1461 : octetBasin 131072 100 2 24799 131072 301670 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=31817) (by decide)
  apply octet_step (z:=30203) (by decide)
  apply octet_step (z:=86012) (by decide)
  apply octet_step (z:=244943) (by decide)
  apply octet_step (z:=697517) (by decide)
  apply octet_step (z:=220700) (by decide)
  apply octet_step (z:=69832) (by decide)
  apply octet_step (z:=7366) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1462 : octetBasin 131072 100 2 90335 131072 366277 531441=true := by decide
private theorem basis_17_1460 : octetBasin 131072 100 3 24799 65536 201113 531441=true := octet_join (by decide) basis_17_1461 basis_17_1462
private theorem basis_17_1464 : octetBasin 131072 100 2 57567 131072 233417 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=73855) (by decide)
  apply octet_step (z:=630949) (by decide)
  apply octet_step (z:=598913) (by decide)
  apply octet_step (z:=568502) (by decide)
  apply octet_step (z:=539635) (by decide)
  apply octet_step (z:=512234) (by decide)
  apply octet_step (z:=54026) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1465 : octetBasin 131072 100 2 123103 131072 166379 177147=true := by decide
private theorem basis_17_1463 : octetBasin 131072 100 3 57567 65536 155611 177147=true := octet_join (by decide) basis_17_1464 basis_17_1465
private theorem basis_17_1459 : octetBasin 131072 100 4 24799 32768 134075 177147=true := octet_join (by decide) basis_17_1460 basis_17_1463
private theorem basis_17_1457 : octetBasin 131072 100 5 8415 16384 30334 59049=true := octet_join (by decide) basis_17_1458 basis_17_1459
private theorem basis_17_1455 : octetBasin 131072 100 6 223 8192 1619 59049=true := octet_join (by decide) basis_17_1456 basis_17_1457
private theorem basis_17_1466 : octetBasin 131072 100 6 4319 8192 10381 19683=true := by decide
private theorem basis_17_1454 : octetBasin 131072 100 7 223 4096 1079 19683=true := octet_join (by decide) basis_17_1455 basis_17_1466
private theorem basis_17_1468 : octetBasin 131072 100 6 2271 8192 1820 6561=true := by decide
private theorem basis_17_1470 : octetBasin 131072 100 5 6367 16384 7651 19683=true := by decide
private theorem basis_17_1474 : octetBasin 131072 100 2 14559 131072 59039 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=504377) (by decide)
  apply octet_step (z:=478766) (by decide)
  apply octet_step (z:=50495) (by decide)
  apply octet_step (z:=143795) (by decide)
  apply octet_step (z:=15166) (by decide)
  apply octet_step (z:=43193) (by decide)
  apply octet_step (z:=13667) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1475 : octetBasin 131072 100 2 80095 131072 108253 177147=true := by decide
private theorem basis_17_1473 : octetBasin 131072 100 3 14559 65536 39359 177147=true := octet_join (by decide) basis_17_1474 basis_17_1475
private theorem basis_17_1476 : octetBasin 131072 100 3 47327 65536 42644 59049=true := by decide
private theorem basis_17_1472 : octetBasin 131072 100 4 14559 32768 26239 59049=true := octet_join (by decide) basis_17_1473 basis_17_1476
private theorem basis_17_1477 : octetBasin 131072 100 4 30943 32768 167291 177147=true := by decide
private theorem basis_17_1471 : octetBasin 131072 100 5 14559 16384 52478 59049=true := octet_join (by decide) basis_17_1472 basis_17_1477
private theorem basis_17_1469 : octetBasin 131072 100 6 6367 8192 15302 19683=true := octet_join (by decide) basis_17_1470 basis_17_1471
private theorem basis_17_1467 : octetBasin 131072 100 7 2271 4096 3640 6561=true := octet_join (by decide) basis_17_1468 basis_17_1469
private theorem basis_17_1453 : octetBasin 131072 100 8 223 2048 719 6561=true := octet_join (by decide) basis_17_1454 basis_17_1467
private theorem basis_17_1480 : octetBasin 131072 100 6 1247 8192 1000 6561=true := by decide
private theorem basis_17_1482 : octetBasin 131072 100 5 5343 16384 6421 19683=true := by decide
private theorem basis_17_1484 : octetBasin 131072 100 4 13535 32768 24394 59049=true := by decide
private theorem basis_17_1486 : octetBasin 131072 100 3 29919 65536 80878 177147=true := by decide
private theorem basis_17_1488 : octetBasin 131072 100 2 62687 131072 762533 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=723815) (by decide)
  apply octet_step (z:=6183539) (by decide)
  apply octet_step (z:=1956511) (by decide)
  apply octet_step (z:=16714421) (by decide)
  apply octet_step (z:=1762850) (by decide)
  apply octet_step (z:=185926) (by decide)
  apply octet_step (z:=19610) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1489 : octetBasin 131072 100 2 128223 131072 519898 531441=true := by decide
private theorem basis_17_1487 : octetBasin 131072 100 3 62687 65536 508355 531441=true := octet_join (by decide) basis_17_1488 basis_17_1489
private theorem basis_17_1485 : octetBasin 131072 100 4 29919 32768 161756 177147=true := octet_join (by decide) basis_17_1486 basis_17_1487
private theorem basis_17_1483 : octetBasin 131072 100 5 13535 16384 48788 59049=true := octet_join (by decide) basis_17_1484 basis_17_1485
private theorem basis_17_1481 : octetBasin 131072 100 6 5343 8192 12842 19683=true := octet_join (by decide) basis_17_1482 basis_17_1483
private theorem basis_17_1479 : octetBasin 131072 100 7 1247 4096 2000 6561=true := octet_join (by decide) basis_17_1480 basis_17_1481
private theorem basis_17_1490 : octetBasin 131072 100 7 3295 4096 1760 2187=true := by decide
private theorem basis_17_1478 : octetBasin 131072 100 8 1247 2048 1333 2187=true := octet_join (by decide) basis_17_1479 basis_17_1490
private theorem basis_17_1452 : octetBasin 131072 100 9 223 1024 479 2187=true := octet_join (by decide) basis_17_1453 basis_17_1478
private theorem basis_17_1491 : octetBasin 131072 100 9 735 1024 524 729=true := by decide
private theorem basis_17_1451 : octetBasin 131072 100 10 223 512 319 729=true := octet_join (by decide) basis_17_1452 basis_17_1491
private theorem basis_17_1496 : octetBasin 131072 100 6 479 8192 1154 19683=true := by decide
private theorem basis_17_1498 : octetBasin 131072 100 5 4575 16384 49481 177147=true := by decide
private theorem basis_17_1502 : octetBasin 131072 100 2 12767 131072 17257 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=16382) (by decide)
  apply octet_step (z:=139967) (by decide)
  apply octet_step (z:=1195742) (by decide)
  apply octet_step (z:=3405068) (by decide)
  apply octet_step (z:=359129) (by decide)
  apply octet_step (z:=37877) (by decide)
  apply octet_step (z:=11987) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1503 : octetBasin 131072 100 2 78303 131072 317492 531441=true := by decide
private theorem basis_17_1501 : octetBasin 131072 100 3 12767 65536 34514 177147=true := octet_join (by decide) basis_17_1502 basis_17_1503
private theorem basis_17_1504 : octetBasin 131072 100 3 45535 65536 41029 59049=true := by decide
private theorem basis_17_1500 : octetBasin 131072 100 4 12767 32768 23009 59049=true := octet_join (by decide) basis_17_1501 basis_17_1504
private theorem basis_17_1505 : octetBasin 131072 100 4 29151 32768 157601 177147=true := by decide
private theorem basis_17_1499 : octetBasin 131072 100 5 12767 16384 46018 59049=true := octet_join (by decide) basis_17_1500 basis_17_1505
private theorem basis_17_1497 : octetBasin 131072 100 6 4575 8192 32987 59049=true := octet_join (by decide) basis_17_1498 basis_17_1499
private theorem basis_17_1495 : octetBasin 131072 100 7 479 4096 2308 19683=true := octet_join (by decide) basis_17_1496 basis_17_1497
private theorem basis_17_1508 : octetBasin 131072 100 5 2527 16384 27337 177147=true := by decide
private theorem basis_17_1511 : octetBasin 131072 100 3 10719 65536 86933 531441=true := by decide
private theorem basis_17_1513 : octetBasin 131072 100 2 43487 131072 1586942 4782969=true := by decide
private theorem basis_17_1514 : octetBasin 131072 100 2 109023 131072 1326142 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=3776402) (by decide)
  apply octet_step (z:=1194878) (by decide)
  apply octet_step (z:=3402607) (by decide)
  apply octet_step (z:=9689458) (by decide)
  apply octet_step (z:=3065806) (by decide)
  apply octet_step (z:=8730368) (by decide)
  apply octet_step (z:=34103) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1512 : octetBasin 131072 100 3 43487 65536 1057961 1594323=true := octet_join (by decide) basis_17_1513 basis_17_1514
private theorem basis_17_1510 : octetBasin 131072 100 4 10719 32768 173866 531441=true := octet_join (by decide) basis_17_1511 basis_17_1512
private theorem basis_17_1517 : octetBasin 131072 100 2 27103 131072 329690 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=104318) (by decide)
  apply octet_step (z:=297067) (by decide)
  apply octet_step (z:=281983) (by decide)
  apply octet_step (z:=2408980) (by decide)
  apply octet_step (z:=84691) (by decide)
  apply octet_step (z:=80392) (by decide)
  apply octet_step (z:=8480) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1518 : octetBasin 131072 100 2 92639 131072 3380555 4782969=true := by decide
private theorem basis_17_1516 : octetBasin 131072 100 3 27103 65536 659380 1594323=true := octet_join (by decide) basis_17_1517 basis_17_1518
private theorem basis_17_1519 : octetBasin 131072 100 3 59871 65536 4369625 4782969=true := by decide
private theorem basis_17_1515 : octetBasin 131072 100 4 27103 32768 1318760 1594323=true := octet_join (by decide) basis_17_1516 basis_17_1519
private theorem basis_17_1509 : octetBasin 131072 100 5 10719 16384 347732 531441=true := octet_join (by decide) basis_17_1510 basis_17_1515
private theorem basis_17_1507 : octetBasin 131072 100 6 2527 8192 54674 177147=true := octet_join (by decide) basis_17_1508 basis_17_1509
private theorem basis_17_1520 : octetBasin 131072 100 6 6623 8192 47749 59049=true := by decide
private theorem basis_17_1506 : octetBasin 131072 100 7 2527 4096 36449 59049=true := octet_join (by decide) basis_17_1507 basis_17_1520
private theorem basis_17_1494 : octetBasin 131072 100 8 479 2048 4616 19683=true := octet_join (by decide) basis_17_1495 basis_17_1506
private theorem basis_17_1524 : octetBasin 131072 100 5 1503 16384 5422 59049=true := by decide
private theorem basis_17_1527 : octetBasin 131072 100 3 9695 65536 26210 177147=true := by decide
private theorem basis_17_1529 : octetBasin 131072 100 2 42463 131072 516527 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=490298) (by decide)
  apply octet_step (z:=155135) (by decide)
  apply octet_step (z:=3975965) (by decide)
  apply octet_step (z:=1258021) (by decide)
  apply octet_step (z:=398047) (by decide)
  apply octet_step (z:=1133504) (by decide)
  apply octet_step (z:=39851) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1530 : octetBasin 131072 100 2 107999 131072 437896 531441=true := by decide
private theorem basis_17_1528 : octetBasin 131072 100 3 42463 65536 344351 531441=true := octet_join (by decide) basis_17_1529 basis_17_1530
private theorem basis_17_1526 : octetBasin 131072 100 4 9695 32768 52420 177147=true := octet_join (by decide) basis_17_1527 basis_17_1528
private theorem basis_17_1531 : octetBasin 131072 100 4 26079 32768 422981 531441=true := by decide
private theorem basis_17_1525 : octetBasin 131072 100 5 9695 16384 104840 177147=true := octet_join (by decide) basis_17_1526 basis_17_1531
private theorem basis_17_1523 : octetBasin 131072 100 6 1503 8192 10844 59049=true := octet_join (by decide) basis_17_1524 basis_17_1525
private theorem basis_17_1532 : octetBasin 131072 100 6 5599 8192 13456 19683=true := by decide
private theorem basis_17_1522 : octetBasin 131072 100 7 1503 4096 7229 19683=true := octet_join (by decide) basis_17_1523 basis_17_1532
private theorem basis_17_1533 : octetBasin 131072 100 7 3551 4096 5690 6561=true := by decide
private theorem basis_17_1521 : octetBasin 131072 100 8 1503 2048 4819 6561=true := octet_join (by decide) basis_17_1522 basis_17_1533
private theorem basis_17_1493 : octetBasin 131072 100 9 479 1024 3077 6561=true := octet_join (by decide) basis_17_1494 basis_17_1521
private theorem basis_17_1535 : octetBasin 131072 100 8 991 2048 3179 6561=true := by decide
private theorem basis_17_1536 : octetBasin 131072 100 8 2015 2048 2153 2187=true := by decide
private theorem basis_17_1534 : octetBasin 131072 100 9 991 1024 2119 2187=true := octet_join (by decide) basis_17_1535 basis_17_1536
private theorem basis_17_1492 : octetBasin 131072 100 10 479 512 2051 2187=true := octet_join (by decide) basis_17_1493 basis_17_1534
private theorem basis_17_1450 : octetBasin 131072 100 11 223 256 638 729=true := octet_join (by decide) basis_17_1451 basis_17_1492
private theorem basis_17_1448 : octetBasin 131072 100 12 95 128 182 243=true := octet_join (by decide) basis_17_1449 basis_17_1450
private theorem basis_17_1194 : octetBasin 131072 100 13 31 64 121 243=true := octet_join (by decide) basis_17_1195 basis_17_1448
private theorem basis_17_1543 : octetBasin 131072 100 7 63 4096 103 6561=true := by decide
private theorem basis_17_1549 : octetBasin 131072 100 2 2111 131072 25697 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=24394) (by decide)
  apply octet_step (z:=7721) (by decide)
  apply octet_step (z:=21991) (by decide)
  apply octet_step (z:=62626) (by decide)
  apply octet_step (z:=19817) (by decide)
  apply octet_step (z:=18812) (by decide)
  apply octet_step (z:=17860) (by decide)
  apply octet_step (z:=628) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1550 : octetBasin 131072 100 2 67647 131072 274286 531441=true := by decide
private theorem basis_17_1548 : octetBasin 131072 100 3 2111 65536 17131 531441=true := octet_join (by decide) basis_17_1549 basis_17_1550
private theorem basis_17_1551 : octetBasin 131072 100 3 34879 65536 848555 1594323=true := by decide
private theorem basis_17_1547 : octetBasin 131072 100 4 2111 32768 34262 531441=true := octet_join (by decide) basis_17_1548 basis_17_1551
private theorem basis_17_1552 : octetBasin 131072 100 4 18495 32768 99994 177147=true := by decide
private theorem basis_17_1546 : octetBasin 131072 100 5 2111 16384 22841 177147=true := octet_join (by decide) basis_17_1547 basis_17_1552
private theorem basis_17_1553 : octetBasin 131072 100 5 10303 16384 37138 59049=true := by decide
private theorem basis_17_1545 : octetBasin 131072 100 6 2111 8192 15227 59049=true := octet_join (by decide) basis_17_1546 basis_17_1553
private theorem basis_17_1554 : octetBasin 131072 100 6 6207 8192 14917 19683=true := by decide
private theorem basis_17_1544 : octetBasin 131072 100 7 2111 4096 10151 19683=true := octet_join (by decide) basis_17_1545 basis_17_1554
private theorem basis_17_1542 : octetBasin 131072 100 8 63 2048 206 6561=true := octet_join (by decide) basis_17_1543 basis_17_1544
private theorem basis_17_1555 : octetBasin 131072 100 8 1087 2048 1162 2187=true := by decide
private theorem basis_17_1541 : octetBasin 131072 100 9 63 1024 137 2187=true := octet_join (by decide) basis_17_1542 basis_17_1555
private theorem basis_17_1556 : octetBasin 131072 100 9 575 1024 410 729=true := by decide
private theorem basis_17_1540 : octetBasin 131072 100 10 63 512 91 729=true := octet_join (by decide) basis_17_1541 basis_17_1556
private theorem basis_17_1562 : octetBasin 131072 100 5 319 16384 1154 59049=true := by decide
private theorem basis_17_1566 : octetBasin 131072 100 2 8511 131072 34514 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=32764) (by decide)
  apply octet_step (z:=93311) (by decide)
  apply octet_step (z:=797161) (by decide)
  apply octet_step (z:=2270045) (by decide)
  apply octet_step (z:=239419) (by decide)
  apply octet_step (z:=75754) (by decide)
  apply octet_step (z:=7991) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1567 : octetBasin 131072 100 2 74047 131072 100078 177147=true := by decide
private theorem basis_17_1565 : octetBasin 131072 100 3 8511 65536 23009 177147=true := octet_join (by decide) basis_17_1566 basis_17_1567
private theorem basis_17_1568 : octetBasin 131072 100 3 41279 65536 334748 531441=true := by decide
private theorem basis_17_1564 : octetBasin 131072 100 4 8511 32768 46018 177147=true := octet_join (by decide) basis_17_1565 basis_17_1568
private theorem basis_17_1569 : octetBasin 131072 100 4 24895 32768 403775 531441=true := by decide
private theorem basis_17_1563 : octetBasin 131072 100 5 8511 16384 92036 177147=true := octet_join (by decide) basis_17_1564 basis_17_1569
private theorem basis_17_1561 : octetBasin 131072 100 6 319 8192 2308 59049=true := octet_join (by decide) basis_17_1562 basis_17_1563
private theorem basis_17_1573 : octetBasin 131072 100 3 4415 65536 35812 531441=true := by decide
private theorem basis_17_1575 : octetBasin 131072 100 2 37183 131072 452299 1594323=true := by decide
private theorem basis_17_1576 : octetBasin 131072 100 2 102719 131072 3748382 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1186012) (by decide)
  apply octet_step (z:=375263) (by decide)
  apply octet_step (z:=1068623) (by decide)
  apply octet_step (z:=1014358) (by decide)
  apply octet_step (z:=320950) (by decide)
  apply octet_step (z:=304654) (by decide)
  apply octet_step (z:=96395) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1574 : octetBasin 131072 100 3 37183 65536 904598 1594323=true := octet_join (by decide) basis_17_1575 basis_17_1576
private theorem basis_17_1572 : octetBasin 131072 100 4 4415 32768 71624 531441=true := octet_join (by decide) basis_17_1573 basis_17_1574
private theorem basis_17_1577 : octetBasin 131072 100 4 20799 32768 112448 177147=true := by decide
private theorem basis_17_1571 : octetBasin 131072 100 5 4415 16384 47749 177147=true := octet_join (by decide) basis_17_1572 basis_17_1577
private theorem basis_17_1578 : octetBasin 131072 100 5 12607 16384 408968 531441=true := by decide
private theorem basis_17_1570 : octetBasin 131072 100 6 4415 8192 95498 177147=true := octet_join (by decide) basis_17_1571 basis_17_1578
private theorem basis_17_1560 : octetBasin 131072 100 7 319 4096 4616 59049=true := octet_join (by decide) basis_17_1561 basis_17_1570
private theorem basis_17_1580 : octetBasin 131072 100 6 2367 8192 5690 19683=true := by decide
private theorem basis_17_1582 : octetBasin 131072 100 5 6463 16384 69893 177147=true := by decide
private theorem basis_17_1584 : octetBasin 131072 100 4 14655 32768 26411 59049=true := by decide
private theorem basis_17_1586 : octetBasin 131072 100 3 31039 65536 251711 531441=true := by decide
private theorem basis_17_1588 : octetBasin 131072 100 2 63807 131072 258716 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=245582) (by decide)
  apply octet_step (z:=233113) (by decide)
  apply octet_step (z:=73759) (by decide)
  apply octet_step (z:=210043) (by decide)
  apply octet_step (z:=199378) (by decide)
  apply octet_step (z:=189256) (by decide)
  apply octet_step (z:=59885) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1589 : octetBasin 131072 100 2 129343 131072 174812 177147=true := by decide
private theorem basis_17_1587 : octetBasin 131072 100 3 63807 65536 172477 177147=true := octet_join (by decide) basis_17_1588 basis_17_1589
private theorem basis_17_1585 : octetBasin 131072 100 4 31039 32768 167807 177147=true := octet_join (by decide) basis_17_1586 basis_17_1587
private theorem basis_17_1583 : octetBasin 131072 100 5 14655 16384 52822 59049=true := octet_join (by decide) basis_17_1584 basis_17_1585
private theorem basis_17_1581 : octetBasin 131072 100 6 6463 8192 46595 59049=true := octet_join (by decide) basis_17_1582 basis_17_1583
private theorem basis_17_1579 : octetBasin 131072 100 7 2367 4096 11380 19683=true := octet_join (by decide) basis_17_1580 basis_17_1581
private theorem basis_17_1559 : octetBasin 131072 100 8 319 2048 3077 19683=true := octet_join (by decide) basis_17_1560 basis_17_1579
private theorem basis_17_1593 : octetBasin 131072 100 5 1343 16384 1615 19683=true := by decide
private theorem basis_17_1595 : octetBasin 131072 100 4 9535 32768 17185 59049=true := by decide
private theorem basis_17_1597 : octetBasin 131072 100 3 25919 65536 210194 531441=true := by decide
private theorem basis_17_1599 : octetBasin 131072 100 2 58687 131072 79319 177147=true := by decide
private theorem basis_17_1600 : octetBasin 131072 100 2 124223 131072 503678 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1434307) (by decide)
  apply octet_step (z:=1361474) (by decide)
  apply octet_step (z:=430780) (by decide)
  apply octet_step (z:=408908) (by decide)
  apply octet_step (z:=129383) (by decide)
  apply octet_step (z:=1105325) (by decide)
  apply octet_step (z:=349733) (by decide)
  apply octet_step (z:=110659) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1598 : octetBasin 131072 100 3 58687 65536 158638 177147=true := octet_join (by decide) basis_17_1599 basis_17_1600
private theorem basis_17_1596 : octetBasin 131072 100 4 25919 32768 140129 177147=true := octet_join (by decide) basis_17_1597 basis_17_1598
private theorem basis_17_1594 : octetBasin 131072 100 5 9535 16384 34370 59049=true := octet_join (by decide) basis_17_1595 basis_17_1596
private theorem basis_17_1592 : octetBasin 131072 100 6 1343 8192 3230 19683=true := octet_join (by decide) basis_17_1593 basis_17_1594
private theorem basis_17_1601 : octetBasin 131072 100 6 5439 8192 4357 6561=true := by decide
private theorem basis_17_1591 : octetBasin 131072 100 7 1343 4096 2153 6561=true := octet_join (by decide) basis_17_1592 basis_17_1601
private theorem basis_17_1602 : octetBasin 131072 100 7 3391 4096 16301 19683=true := by decide
private theorem basis_17_1590 : octetBasin 131072 100 8 1343 2048 4306 6561=true := octet_join (by decide) basis_17_1591 basis_17_1602
private theorem basis_17_1558 : octetBasin 131072 100 9 319 1024 2051 6561=true := octet_join (by decide) basis_17_1559 basis_17_1590
private theorem basis_17_1607 : octetBasin 131072 100 5 831 16384 1000 19683=true := by decide
private theorem basis_17_1610 : octetBasin 131072 100 3 9023 65536 24394 177147=true := by decide
private theorem basis_17_1612 : octetBasin 131072 100 2 41791 131072 508355 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=482543) (by decide)
  apply octet_step (z:=4122359) (by decide)
  apply octet_step (z:=3913022) (by decide)
  apply octet_step (z:=11142947) (by decide)
  apply octet_step (z:=1175233) (by decide)
  apply octet_step (z:=371852) (by decide)
  apply octet_step (z:=13073) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1613 : octetBasin 131072 100 2 107327 131072 435172 531441=true := by decide
private theorem basis_17_1611 : octetBasin 131072 100 3 41791 65536 338903 531441=true := octet_join (by decide) basis_17_1612 basis_17_1613
private theorem basis_17_1609 : octetBasin 131072 100 4 9023 32768 48788 177147=true := octet_join (by decide) basis_17_1610 basis_17_1611
private theorem basis_17_1614 : octetBasin 131072 100 4 25407 32768 45787 59049=true := by decide
private theorem basis_17_1608 : octetBasin 131072 100 5 9023 16384 32525 59049=true := octet_join (by decide) basis_17_1609 basis_17_1614
private theorem basis_17_1606 : octetBasin 131072 100 6 831 8192 2000 19683=true := octet_join (by decide) basis_17_1607 basis_17_1608
private theorem basis_17_1615 : octetBasin 131072 100 6 4927 8192 3947 6561=true := by decide
private theorem basis_17_1605 : octetBasin 131072 100 7 831 4096 1333 6561=true := octet_join (by decide) basis_17_1606 basis_17_1615
private theorem basis_17_1616 : octetBasin 131072 100 7 2879 4096 13841 19683=true := by decide
private theorem basis_17_1604 : octetBasin 131072 100 8 831 2048 2666 6561=true := octet_join (by decide) basis_17_1605 basis_17_1616
private theorem basis_17_1617 : octetBasin 131072 100 8 1855 2048 1982 2187=true := by decide
private theorem basis_17_1603 : octetBasin 131072 100 9 831 1024 1777 2187=true := octet_join (by decide) basis_17_1604 basis_17_1617
private theorem basis_17_1557 : octetBasin 131072 100 10 319 512 1367 2187=true := octet_join (by decide) basis_17_1558 basis_17_1603
private theorem basis_17_1539 : octetBasin 131072 100 11 63 256 182 729=true := octet_join (by decide) basis_17_1540 basis_17_1557
private theorem basis_17_1621 : octetBasin 131072 100 8 191 2048 205 2187=true := by decide
private theorem basis_17_1624 : octetBasin 131072 100 6 1215 8192 974 6561=true := by decide
private theorem basis_17_1626 : octetBasin 131072 100 5 5311 16384 6382 19683=true := by decide
private theorem basis_17_1630 : octetBasin 131072 100 2 13503 131072 164267 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=155927) (by decide)
  apply octet_step (z:=49337) (by decide)
  apply octet_step (z:=15611) (by decide)
  apply octet_step (z:=44459) (by decide)
  apply octet_step (z:=42203) (by decide)
  apply octet_step (z:=40061) (by decide)
  apply octet_step (z:=38029) (by decide)
  apply octet_step (z:=1337) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1631 : octetBasin 131072 100 2 79039 131072 320476 531441=true := by decide
private theorem basis_17_1629 : octetBasin 131072 100 3 13503 65536 109511 531441=true := octet_join (by decide) basis_17_1630 basis_17_1631
private theorem basis_17_1632 : octetBasin 131072 100 3 46271 65536 125077 177147=true := by decide
private theorem basis_17_1628 : octetBasin 131072 100 4 13503 32768 73007 177147=true := octet_join (by decide) basis_17_1629 basis_17_1632
private theorem basis_17_1633 : octetBasin 131072 100 4 29887 32768 53860 59049=true := by decide
private theorem basis_17_1627 : octetBasin 131072 100 5 13503 16384 48671 59049=true := octet_join (by decide) basis_17_1628 basis_17_1633
private theorem basis_17_1625 : octetBasin 131072 100 6 5311 8192 12764 19683=true := octet_join (by decide) basis_17_1626 basis_17_1627
private theorem basis_17_1623 : octetBasin 131072 100 7 1215 4096 1948 6561=true := octet_join (by decide) basis_17_1624 basis_17_1625
private theorem basis_17_1634 : octetBasin 131072 100 7 3263 4096 15686 19683=true := by decide
private theorem basis_17_1622 : octetBasin 131072 100 8 1215 2048 3896 6561=true := octet_join (by decide) basis_17_1623 basis_17_1634
private theorem basis_17_1620 : octetBasin 131072 100 9 191 1024 410 2187=true := octet_join (by decide) basis_17_1621 basis_17_1622
private theorem basis_17_1642 : octetBasin 131072 100 2 703 131072 25697 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=24394) (by decide)
  apply octet_step (z:=7721) (by decide)
  apply octet_step (z:=21991) (by decide)
  apply octet_step (z:=62626) (by decide)
  apply octet_step (z:=19817) (by decide)
  apply octet_step (z:=18812) (by decide)
  apply octet_step (z:=17860) (by decide)
  apply octet_step (z:=628) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1643 : octetBasin 131072 100 2 66239 131072 805727 1594323=true := by decide
private theorem basis_17_1641 : octetBasin 131072 100 3 703 65536 17131 1594323=true := octet_join (by decide) basis_17_1642 basis_17_1643
private theorem basis_17_1645 : octetBasin 131072 100 2 33471 131072 1221439 4782969=true := by decide
private theorem basis_17_1646 : octetBasin 131072 100 2 99007 131072 10838771 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=10288367) (by decide)
  apply octet_step (z:=87893207) (by decide)
  apply octet_step (z:=83429882) (by decide)
  apply octet_step (z:=79193213) (by decide)
  apply octet_step (z:=75171685) (by decide)
  apply octet_step (z:=7928264) (by decide)
  apply octet_step (z:=836185) (by decide)
  apply octet_step (z:=264575) (by decide)
  apply octet_step (z:=2260264) (by decide)
  apply octet_step (z:=79463) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1644 : octetBasin 131072 100 3 33471 65536 2442878 4782969=true := octet_join (by decide) basis_17_1645 basis_17_1646
private theorem basis_17_1640 : octetBasin 131072 100 4 703 32768 34262 1594323=true := octet_join (by decide) basis_17_1641 basis_17_1644
private theorem basis_17_1647 : octetBasin 131072 100 4 17087 32768 277141 531441=true := by decide
private theorem basis_17_1639 : octetBasin 131072 100 5 703 16384 22841 531441=true := octet_join (by decide) basis_17_1640 basis_17_1647
private theorem basis_17_1648 : octetBasin 131072 100 5 8895 16384 96187 177147=true := by decide
private theorem basis_17_1638 : octetBasin 131072 100 6 703 8192 15227 177147=true := octet_join (by decide) basis_17_1639 basis_17_1648
private theorem basis_17_1649 : octetBasin 131072 100 6 4799 8192 34600 59049=true := by decide
private theorem basis_17_1637 : octetBasin 131072 100 7 703 4096 10151 59049=true := octet_join (by decide) basis_17_1638 basis_17_1649
private theorem basis_17_1655 : octetBasin 131072 100 2 2751 131072 33479 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=31780) (by decide)
  apply octet_step (z:=10057) (by decide)
  apply octet_step (z:=9548) (by decide)
  apply octet_step (z:=3023) (by decide)
  apply octet_step (z:=8612) (by decide)
  apply octet_step (z:=8180) (by decide)
  apply octet_step (z:=2591) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1656 : octetBasin 131072 100 2 68287 131072 276880 531441=true := by decide
private theorem basis_17_1654 : octetBasin 131072 100 3 2751 65536 22319 531441=true := octet_join (by decide) basis_17_1655 basis_17_1656
private theorem basis_17_1657 : octetBasin 131072 100 3 35519 65536 96013 177147=true := by decide
private theorem basis_17_1653 : octetBasin 131072 100 4 2751 32768 14879 177147=true := octet_join (by decide) basis_17_1654 basis_17_1657
private theorem basis_17_1658 : octetBasin 131072 100 4 19135 32768 34484 59049=true := by decide
private theorem basis_17_1652 : octetBasin 131072 100 5 2751 16384 9919 59049=true := octet_join (by decide) basis_17_1653 basis_17_1658
private theorem basis_17_1659 : octetBasin 131072 100 5 10943 16384 118331 177147=true := by decide
private theorem basis_17_1651 : octetBasin 131072 100 6 2751 8192 19838 59049=true := octet_join (by decide) basis_17_1652 basis_17_1659
private theorem basis_17_1661 : octetBasin 131072 100 5 6847 16384 8227 19683=true := by decide
private theorem basis_17_1665 : octetBasin 131072 100 2 15039 131072 60983 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=173663) (by decide)
  apply octet_step (z:=164845) (by decide)
  apply octet_step (z:=52159) (by decide)
  apply octet_step (z:=445601) (by decide)
  apply octet_step (z:=422975) (by decide)
  apply octet_step (z:=1204490) (by decide)
  apply octet_step (z:=127037) (by decide)
  apply octet_step (z:=40196) (by decide)
  apply octet_step (z:=4240) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1666 : octetBasin 131072 100 2 80575 131072 108901 177147=true := by decide
private theorem basis_17_1664 : octetBasin 131072 100 3 15039 65536 40655 177147=true := octet_join (by decide) basis_17_1665 basis_17_1666
private theorem basis_17_1667 : octetBasin 131072 100 3 47807 65536 43076 59049=true := by decide
private theorem basis_17_1663 : octetBasin 131072 100 4 15039 32768 27103 59049=true := octet_join (by decide) basis_17_1664 basis_17_1667
private theorem basis_17_1668 : octetBasin 131072 100 4 31423 32768 169883 177147=true := by decide
private theorem basis_17_1662 : octetBasin 131072 100 5 15039 16384 54206 59049=true := octet_join (by decide) basis_17_1663 basis_17_1668
private theorem basis_17_1660 : octetBasin 131072 100 6 6847 8192 16454 19683=true := octet_join (by decide) basis_17_1661 basis_17_1662
private theorem basis_17_1650 : octetBasin 131072 100 7 2751 4096 13225 19683=true := octet_join (by decide) basis_17_1651 basis_17_1660
private theorem basis_17_1636 : octetBasin 131072 100 8 703 2048 6767 19683=true := octet_join (by decide) basis_17_1637 basis_17_1650
private theorem basis_17_1670 : octetBasin 131072 100 7 1727 4096 2768 6561=true := by decide
private theorem basis_17_1672 : octetBasin 131072 100 6 3775 8192 9073 19683=true := by decide
private theorem basis_17_1674 : octetBasin 131072 100 5 7871 16384 28372 59049=true := by decide
private theorem basis_17_1676 : octetBasin 131072 100 4 16063 32768 86845 177147=true := by decide
private theorem basis_17_1678 : octetBasin 131072 100 3 32447 65536 263128 531441=true := by decide
private theorem basis_17_1680 : octetBasin 131072 100 2 65215 131072 793273 1594323=true := by decide
private theorem basis_17_1681 : octetBasin 131072 100 2 130751 131072 4771304 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=503225) (by decide)
  apply octet_step (z:=159224) (by decide)
  apply octet_step (z:=151145) (by decide)
  apply octet_step (z:=143471) (by decide)
  apply octet_step (z:=408559) (by decide)
  apply octet_step (z:=3490316) (by decide)
  apply octet_step (z:=368120) (by decide)
  apply octet_step (z:=349433) (by decide)
  apply octet_step (z:=331690) (by decide)
  apply octet_step (z:=3887) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1679 : octetBasin 131072 100 3 65215 65536 1586546 1594323=true := octet_join (by decide) basis_17_1680 basis_17_1681
private theorem basis_17_1677 : octetBasin 131072 100 4 32447 32768 526256 531441=true := octet_join (by decide) basis_17_1678 basis_17_1679
private theorem basis_17_1675 : octetBasin 131072 100 5 16063 16384 173690 177147=true := octet_join (by decide) basis_17_1676 basis_17_1677
private theorem basis_17_1673 : octetBasin 131072 100 6 7871 8192 56744 59049=true := octet_join (by decide) basis_17_1674 basis_17_1675
private theorem basis_17_1671 : octetBasin 131072 100 7 3775 4096 18146 19683=true := octet_join (by decide) basis_17_1672 basis_17_1673
private theorem basis_17_1669 : octetBasin 131072 100 8 1727 2048 5536 6561=true := octet_join (by decide) basis_17_1670 basis_17_1671
private theorem basis_17_1635 : octetBasin 131072 100 9 703 1024 4511 6561=true := octet_join (by decide) basis_17_1636 basis_17_1669
private theorem basis_17_1619 : octetBasin 131072 100 10 191 512 820 2187=true := octet_join (by decide) basis_17_1620 basis_17_1635
private theorem basis_17_1687 : octetBasin 131072 100 5 447 16384 1615 59049=true := by decide
private theorem basis_17_1690 : octetBasin 131072 100 3 8639 65536 210194 1594323=true := by decide
private theorem basis_17_1692 : octetBasin 131072 100 2 41407 131072 503678 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1434307) (by decide)
  apply octet_step (z:=1361474) (by decide)
  apply octet_step (z:=430780) (by decide)
  apply octet_step (z:=408908) (by decide)
  apply octet_step (z:=129383) (by decide)
  apply octet_step (z:=1105325) (by decide)
  apply octet_step (z:=349733) (by decide)
  apply octet_step (z:=110659) (by decide)
  apply octet_step (z:=35014) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1693 : octetBasin 131072 100 2 106943 131072 433613 531441=true := by decide
private theorem basis_17_1691 : octetBasin 131072 100 3 41407 65536 335785 531441=true := octet_join (by decide) basis_17_1692 basis_17_1693
private theorem basis_17_1689 : octetBasin 131072 100 4 8639 32768 140129 531441=true := octet_join (by decide) basis_17_1690 basis_17_1691
private theorem basis_17_1694 : octetBasin 131072 100 4 25023 32768 135283 177147=true := by decide
private theorem basis_17_1688 : octetBasin 131072 100 5 8639 16384 93419 177147=true := octet_join (by decide) basis_17_1689 basis_17_1694
private theorem basis_17_1686 : octetBasin 131072 100 6 447 8192 3230 59049=true := octet_join (by decide) basis_17_1687 basis_17_1688
private theorem basis_17_1699 : octetBasin 131072 100 2 4543 131072 6142 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=52487) (by decide)
  apply octet_step (z:=49823) (by decide)
  apply octet_step (z:=425645) (by decide)
  apply octet_step (z:=134678) (by decide)
  apply octet_step (z:=42614) (by decide)
  apply octet_step (z:=13484) (by decide)
  apply octet_step (z:=4268) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1700 : octetBasin 131072 100 2 70079 131072 284147 531441=true := by decide
private theorem basis_17_1698 : octetBasin 131072 100 3 4543 65536 12284 177147=true := octet_join (by decide) basis_17_1699 basis_17_1700
private theorem basis_17_1701 : octetBasin 131072 100 3 37311 65536 33619 59049=true := by decide
private theorem basis_17_1697 : octetBasin 131072 100 4 4543 32768 8189 59049=true := octet_join (by decide) basis_17_1698 basis_17_1701
private theorem basis_17_1702 : octetBasin 131072 100 4 20927 32768 12571 19683=true := by decide
private theorem basis_17_1696 : octetBasin 131072 100 5 4543 16384 5459 19683=true := octet_join (by decide) basis_17_1697 basis_17_1702
private theorem basis_17_1703 : octetBasin 131072 100 5 12735 16384 45902 59049=true := by decide
private theorem basis_17_1695 : octetBasin 131072 100 6 4543 8192 10918 19683=true := octet_join (by decide) basis_17_1696 basis_17_1703
private theorem basis_17_1685 : octetBasin 131072 100 7 447 4096 2153 19683=true := octet_join (by decide) basis_17_1686 basis_17_1695
private theorem basis_17_1706 : octetBasin 131072 100 5 2495 16384 8996 59049=true := by decide
private theorem basis_17_1710 : octetBasin 131072 100 2 10687 131072 43336 531441=true := by decide
private theorem basis_17_1711 : octetBasin 131072 100 2 76223 131072 927170 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=880091) (by decide)
  apply octet_step (z:=835400) (by decide)
  apply octet_step (z:=264329) (by decide)
  apply octet_step (z:=752723) (by decide)
  apply octet_step (z:=2143502) (by decide)
  apply octet_step (z:=678218) (by decide)
  apply octet_step (z:=214595) (by decide)
  apply octet_step (z:=67900) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1709 : octetBasin 131072 100 3 10687 65536 86672 531441=true := octet_join (by decide) basis_17_1710 basis_17_1711
private theorem basis_17_1712 : octetBasin 131072 100 3 43455 65536 117464 177147=true := by decide
private theorem basis_17_1708 : octetBasin 131072 100 4 10687 32768 57781 177147=true := octet_join (by decide) basis_17_1709 basis_17_1712
private theorem basis_17_1713 : octetBasin 131072 100 4 27071 32768 439064 531441=true := by decide
private theorem basis_17_1707 : octetBasin 131072 100 5 10687 16384 115562 177147=true := octet_join (by decide) basis_17_1708 basis_17_1713
private theorem basis_17_1705 : octetBasin 131072 100 6 2495 8192 17992 59049=true := octet_join (by decide) basis_17_1706 basis_17_1707
private theorem basis_17_1716 : octetBasin 131072 100 4 6591 32768 106913 531441=true := by decide
private theorem basis_17_1719 : octetBasin 131072 100 2 22975 131072 279476 1594323=true := by decide
private theorem basis_17_1720 : octetBasin 131072 100 2 88511 131072 358879 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1021967) (by decide)
  apply octet_step (z:=323357) (by decide)
  apply octet_step (z:=102313) (by decide)
  apply octet_step (z:=874070) (by decide)
  apply octet_step (z:=276562) (by decide)
  apply octet_step (z:=787562) (by decide)
  apply octet_step (z:=27688) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1718 : octetBasin 131072 100 3 22975 65536 186317 531441=true := octet_join (by decide) basis_17_1719 basis_17_1720
private theorem basis_17_1721 : octetBasin 131072 100 3 55743 65536 150679 177147=true := by decide
private theorem basis_17_1717 : octetBasin 131072 100 4 22975 32768 124211 177147=true := octet_join (by decide) basis_17_1718 basis_17_1721
private theorem basis_17_1715 : octetBasin 131072 100 5 6591 16384 71275 177147=true := octet_join (by decide) basis_17_1716 basis_17_1717
private theorem basis_17_1723 : octetBasin 131072 100 4 14783 32768 239773 531441=true := by decide
private theorem basis_17_1726 : octetBasin 131072 100 2 31167 131072 1137361 4782969=true := by decide
private theorem basis_17_1727 : octetBasin 131072 100 2 96703 131072 10586537 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=90440468) (by decide)
  apply octet_step (z:=3179548) (by decide)
  apply octet_step (z:=1006030) (by decide)
  apply octet_step (z:=2864834) (by decide)
  apply octet_step (z:=2719358) (by decide)
  apply octet_step (z:=7743802) (by decide)
  apply octet_step (z:=2450189) (by decide)
  apply octet_step (z:=258419) (by decide)
  apply octet_step (z:=81766) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1725 : octetBasin 131072 100 3 31167 65536 2274722 4782969=true := octet_join (by decide) basis_17_1726 basis_17_1727
private theorem basis_17_1728 : octetBasin 131072 100 3 63935 65536 1555402 1594323=true := by decide
private theorem basis_17_1724 : octetBasin 131072 100 4 31167 32768 1516481 1594323=true := octet_join (by decide) basis_17_1725 basis_17_1728
private theorem basis_17_1722 : octetBasin 131072 100 5 14783 16384 479546 531441=true := octet_join (by decide) basis_17_1723 basis_17_1724
private theorem basis_17_1714 : octetBasin 131072 100 6 6591 8192 142550 177147=true := octet_join (by decide) basis_17_1715 basis_17_1722
private theorem basis_17_1704 : octetBasin 131072 100 7 2495 4096 35984 59049=true := octet_join (by decide) basis_17_1705 basis_17_1714
private theorem basis_17_1684 : octetBasin 131072 100 8 447 2048 4306 19683=true := octet_join (by decide) basis_17_1685 basis_17_1704
private theorem basis_17_1734 : octetBasin 131072 100 3 1471 65536 35812 1594323=true := by decide
private theorem basis_17_1736 : octetBasin 131072 100 2 34239 131072 3748382 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1186012) (by decide)
  apply octet_step (z:=375263) (by decide)
  apply octet_step (z:=1068623) (by decide)
  apply octet_step (z:=1014358) (by decide)
  apply octet_step (z:=320950) (by decide)
  apply octet_step (z:=304654) (by decide)
  apply octet_step (z:=96395) (by decide)
  apply octet_step (z:=91502) (by decide)
  apply octet_step (z:=86858) (by decide)
  apply octet_step (z:=27485) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1737 : octetBasin 131072 100 2 99775 131072 3640945 4782969=true := by decide
private theorem basis_17_1735 : octetBasin 131072 100 3 34239 65536 2498921 4782969=true := octet_join (by decide) basis_17_1736 basis_17_1737
private theorem basis_17_1733 : octetBasin 131072 100 4 1471 32768 71624 1594323=true := octet_join (by decide) basis_17_1734 basis_17_1735
private theorem basis_17_1738 : octetBasin 131072 100 4 17855 32768 289595 531441=true := by decide
private theorem basis_17_1732 : octetBasin 131072 100 5 1471 16384 47749 531441=true := octet_join (by decide) basis_17_1733 basis_17_1738
private theorem basis_17_1742 : octetBasin 131072 100 2 9663 131072 1057961 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=9038141) (by decide)
  apply octet_step (z:=2859725) (by decide)
  apply octet_step (z:=301612) (by decide)
  apply octet_step (z:=31811) (by decide)
  apply octet_step (z:=10066) (by decide)
  apply octet_step (z:=28673) (by decide)
  apply octet_step (z:=9073) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1743 : octetBasin 131072 100 2 75199 131072 2744138 4782969=true := by decide
private theorem basis_17_1741 : octetBasin 131072 100 3 9663 65536 705307 4782969=true := octet_join (by decide) basis_17_1742 basis_17_1743
private theorem basis_17_1744 : octetBasin 131072 100 3 42431 65536 9290375 14348907=true := by decide
private theorem basis_17_1740 : octetBasin 131072 100 4 9663 32768 1410614 4782969=true := octet_join (by decide) basis_17_1741 basis_17_1744
private theorem basis_17_1747 : octetBasin 131072 100 2 26047 131072 950525 4782969=true := by decide
private theorem basis_17_1748 : octetBasin 131072 100 2 91583 131072 1114003 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=352478) (by decide)
  apply octet_step (z:=1003742) (by decide)
  apply octet_step (z:=2858318) (by decide)
  apply octet_step (z:=2713171) (by decide)
  apply octet_step (z:=7726184) (by decide)
  apply octet_step (z:=271624) (by decide)
  apply octet_step (z:=28649) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1746 : octetBasin 131072 100 3 26047 65536 633683 1594323=true := octet_join (by decide) basis_17_1747 basis_17_1748
private theorem basis_17_1749 : octetBasin 131072 100 3 58815 65536 4292534 4782969=true := by decide
private theorem basis_17_1745 : octetBasin 131072 100 4 26047 32768 1267366 1594323=true := octet_join (by decide) basis_17_1746 basis_17_1749
private theorem basis_17_1739 : octetBasin 131072 100 5 9663 16384 940409 1594323=true := octet_join (by decide) basis_17_1740 basis_17_1745
private theorem basis_17_1731 : octetBasin 131072 100 6 1471 8192 95498 531441=true := octet_join (by decide) basis_17_1732 basis_17_1739
private theorem basis_17_1750 : octetBasin 131072 100 6 5567 8192 120406 177147=true := by decide
private theorem basis_17_1730 : octetBasin 131072 100 7 1471 4096 63665 177147=true := octet_join (by decide) basis_17_1731 basis_17_1750
private theorem basis_17_1751 : octetBasin 131072 100 7 3519 4096 50746 59049=true := by decide
private theorem basis_17_1729 : octetBasin 131072 100 8 1471 2048 42443 59049=true := octet_join (by decide) basis_17_1730 basis_17_1751
private theorem basis_17_1683 : octetBasin 131072 100 9 447 1024 8612 19683=true := octet_join (by decide) basis_17_1684 basis_17_1729
private theorem basis_17_1759 : octetBasin 131072 100 2 959 131072 3893 531441=true := by decide
private theorem basis_17_1760 : octetBasin 131072 100 2 66495 131072 808841 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=2303306) (by decide)
  apply octet_step (z:=728783) (by decide)
  apply octet_step (z:=2075327) (by decide)
  apply octet_step (z:=17729462) (by decide)
  apply octet_step (z:=16829140) (by decide)
  apply octet_step (z:=591650) (by decide)
  apply octet_step (z:=62401) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1758 : octetBasin 131072 100 3 959 65536 7786 531441=true := octet_join (by decide) basis_17_1759 basis_17_1760
private theorem basis_17_1761 : octetBasin 131072 100 3 33727 65536 820520 1594323=true := by decide
private theorem basis_17_1757 : octetBasin 131072 100 4 959 32768 15572 531441=true := octet_join (by decide) basis_17_1758 basis_17_1761
private theorem basis_17_1762 : octetBasin 131072 100 4 17343 32768 93764 177147=true := by decide
private theorem basis_17_1756 : octetBasin 131072 100 5 959 16384 10381 177147=true := octet_join (by decide) basis_17_1757 basis_17_1762
private theorem basis_17_1764 : octetBasin 131072 100 4 9151 32768 148432 531441=true := by decide
private theorem basis_17_1767 : octetBasin 131072 100 2 25535 131072 931844 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=98281) (by decide)
  apply octet_step (z:=279875) (by decide)
  apply octet_step (z:=88555) (by decide)
  apply octet_step (z:=252179) (by decide)
  apply octet_step (z:=239375) (by decide)
  apply octet_step (z:=75740) (by decide)
  apply octet_step (z:=23966) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1768 : octetBasin 131072 100 2 91071 131072 1107776 1594323=true := by decide
private theorem basis_17_1766 : octetBasin 131072 100 3 25535 65536 621229 1594323=true := octet_join (by decide) basis_17_1767 basis_17_1768
private theorem basis_17_1769 : octetBasin 131072 100 3 58303 65536 4255172 4782969=true := by decide
private theorem basis_17_1765 : octetBasin 131072 100 4 25535 32768 1242458 1594323=true := octet_join (by decide) basis_17_1766 basis_17_1769
private theorem basis_17_1763 : octetBasin 131072 100 5 9151 16384 296864 531441=true := octet_join (by decide) basis_17_1764 basis_17_1765
private theorem basis_17_1755 : octetBasin 131072 100 6 959 8192 20762 177147=true := octet_join (by decide) basis_17_1756 basis_17_1763
private theorem basis_17_1772 : octetBasin 131072 100 4 5055 32768 27334 177147=true := by decide
private theorem basis_17_1775 : octetBasin 131072 100 2 21439 131072 782378 4782969=true := by decide
private theorem basis_17_1776 : octetBasin 131072 100 2 86975 131072 1057954 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=334745) (by decide)
  apply octet_step (z:=105916) (by decide)
  apply octet_step (z:=100541) (by decide)
  apply octet_step (z:=95438) (by decide)
  apply octet_step (z:=271781) (by decide)
  apply octet_step (z:=257984) (by decide)
  apply octet_step (z:=9071) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1774 : octetBasin 131072 100 3 21439 65536 521585 1594323=true := octet_join (by decide) basis_17_1775 basis_17_1776
private theorem basis_17_1777 : octetBasin 131072 100 3 54207 65536 439582 531441=true := by decide
private theorem basis_17_1773 : octetBasin 131072 100 4 21439 32768 347723 531441=true := octet_join (by decide) basis_17_1774 basis_17_1777
private theorem basis_17_1771 : octetBasin 131072 100 5 5055 16384 54668 177147=true := octet_join (by decide) basis_17_1772 basis_17_1773
private theorem basis_17_1778 : octetBasin 131072 100 5 13247 16384 47747 59049=true := by decide
private theorem basis_17_1770 : octetBasin 131072 100 6 5055 8192 36445 59049=true := octet_join (by decide) basis_17_1771 basis_17_1778
private theorem basis_17_1754 : octetBasin 131072 100 7 959 4096 13841 59049=true := octet_join (by decide) basis_17_1755 basis_17_1770
private theorem basis_17_1784 : octetBasin 131072 100 2 3007 131072 12197 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=11582) (by decide)
  apply octet_step (z:=32987) (by decide)
  apply octet_step (z:=31313) (by decide)
  apply octet_step (z:=29726) (by decide)
  apply octet_step (z:=9406) (by decide)
  apply octet_step (z:=8930) (by decide)
  apply octet_step (z:=314) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1785 : octetBasin 131072 100 2 68543 131072 833753 1594323=true := by decide
private theorem basis_17_1783 : octetBasin 131072 100 3 3007 65536 24394 531441=true := octet_join (by decide) basis_17_1784 basis_17_1785
private theorem basis_17_1786 : octetBasin 131072 100 3 35775 65536 870344 1594323=true := by decide
private theorem basis_17_1782 : octetBasin 131072 100 4 3007 32768 48788 531441=true := octet_join (by decide) basis_17_1783 basis_17_1786
private theorem basis_17_1789 : octetBasin 131072 100 2 19391 131072 26209 177147=true := by decide
private theorem basis_17_1790 : octetBasin 131072 100 2 84927 131072 344348 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=108955) (by decide)
  apply octet_step (z:=310270) (by decide)
  apply octet_step (z:=2650643) (by decide)
  apply octet_step (z:=2516042) (by decide)
  apply octet_step (z:=796094) (by decide)
  apply octet_step (z:=755669) (by decide)
  apply octet_step (z:=26567) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1788 : octetBasin 131072 100 3 19391 65536 52418 177147=true := octet_join (by decide) basis_17_1789 basis_17_1790
private theorem basis_17_1791 : octetBasin 131072 100 3 52159 65536 422975 531441=true := by decide
private theorem basis_17_1787 : octetBasin 131072 100 4 19391 32768 104836 177147=true := octet_join (by decide) basis_17_1788 basis_17_1791
private theorem basis_17_1781 : octetBasin 131072 100 5 3007 16384 32525 177147=true := octet_join (by decide) basis_17_1782 basis_17_1787
private theorem basis_17_1793 : octetBasin 131072 100 4 11199 32768 20183 59049=true := by decide
private theorem basis_17_1796 : octetBasin 131072 100 2 27583 131072 335528 1594323=true := by decide
private theorem basis_17_1797 : octetBasin 131072 100 2 93119 131072 377563 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=358391) (by decide)
  apply octet_step (z:=340193) (by decide)
  apply octet_step (z:=968759) (by decide)
  apply octet_step (z:=2758697) (by decide)
  apply octet_step (z:=7855825) (by decide)
  apply octet_step (z:=2485633) (by decide)
  apply octet_step (z:=2359412) (by decide)
  apply octet_step (z:=248845) (by decide)
  apply octet_step (z:=26246) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1795 : octetBasin 131072 100 3 27583 65536 223685 531441=true := octet_join (by decide) basis_17_1796 basis_17_1797
private theorem basis_17_1798 : octetBasin 131072 100 3 60351 65536 163135 177147=true := by decide
private theorem basis_17_1794 : octetBasin 131072 100 4 27583 32768 149123 177147=true := octet_join (by decide) basis_17_1795 basis_17_1798
private theorem basis_17_1792 : octetBasin 131072 100 5 11199 16384 40366 59049=true := octet_join (by decide) basis_17_1793 basis_17_1794
private theorem basis_17_1780 : octetBasin 131072 100 6 3007 8192 21683 59049=true := octet_join (by decide) basis_17_1781 basis_17_1792
private theorem basis_17_1801 : octetBasin 131072 100 4 7103 32768 12802 59049=true := by decide
private theorem basis_17_1803 : octetBasin 131072 100 3 23487 65536 63490 177147=true := by decide
private theorem basis_17_1805 : octetBasin 131072 100 2 56255 131072 684287 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=17537552) (by decide)
  apply octet_step (z:=616555) (by decide)
  apply octet_step (z:=585247) (by decide)
  apply octet_step (z:=1666585) (by decide)
  apply octet_step (z:=1581956) (by decide)
  apply octet_step (z:=500543) (by decide)
  apply octet_step (z:=1425377) (by decide)
  apply octet_step (z:=4058990) (by decide)
  apply octet_step (z:=3852872) (by decide)
  apply octet_step (z:=1219076) (by decide)
  apply octet_step (z:=128575) (by decide)
  apply octet_step (z:=366140) (by decide)
  apply octet_step (z:=115850) (by decide)
  apply octet_step (z:=4073) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1806 : octetBasin 131072 100 2 121791 131072 493816 531441=true := by decide
private theorem basis_17_1804 : octetBasin 131072 100 3 56255 65536 456191 531441=true := octet_join (by decide) basis_17_1805 basis_17_1806
private theorem basis_17_1802 : octetBasin 131072 100 4 23487 32768 126980 177147=true := octet_join (by decide) basis_17_1803 basis_17_1804
private theorem basis_17_1800 : octetBasin 131072 100 5 7103 16384 25604 59049=true := octet_join (by decide) basis_17_1801 basis_17_1802
private theorem basis_17_1807 : octetBasin 131072 100 5 15295 16384 18376 19683=true := by decide
private theorem basis_17_1799 : octetBasin 131072 100 6 7103 8192 17069 19683=true := octet_join (by decide) basis_17_1800 basis_17_1807
private theorem basis_17_1779 : octetBasin 131072 100 7 3007 4096 14455 19683=true := octet_join (by decide) basis_17_1780 basis_17_1799
private theorem basis_17_1753 : octetBasin 131072 100 8 959 2048 9227 19683=true := octet_join (by decide) basis_17_1754 basis_17_1779
private theorem basis_17_1810 : octetBasin 131072 100 6 1983 8192 1589 6561=true := by decide
private theorem basis_17_1813 : octetBasin 131072 100 4 6079 32768 10957 59049=true := by decide
private theorem basis_17_1816 : octetBasin 131072 100 2 22463 131072 91084 531441=true := by decide
private theorem basis_17_1817 : octetBasin 131072 100 2 87999 131072 1070414 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1016059) (by decide)
  apply octet_step (z:=2893391) (by decide)
  apply octet_step (z:=2746462) (by decide)
  apply octet_step (z:=2606995) (by decide)
  apply octet_step (z:=824870) (by decide)
  apply octet_step (z:=260995) (by decide)
  apply octet_step (z:=27527) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1815 : octetBasin 131072 100 3 22463 65536 182168 531441=true := octet_join (by decide) basis_17_1816 basis_17_1817
private theorem basis_17_1818 : octetBasin 131072 100 3 55231 65536 149296 177147=true := by decide
private theorem basis_17_1814 : octetBasin 131072 100 4 22463 32768 121445 177147=true := octet_join (by decide) basis_17_1815 basis_17_1818
private theorem basis_17_1812 : octetBasin 131072 100 5 6079 16384 21914 59049=true := octet_join (by decide) basis_17_1813 basis_17_1814
private theorem basis_17_1819 : octetBasin 131072 100 5 14271 16384 17146 19683=true := by decide
private theorem basis_17_1811 : octetBasin 131072 100 6 6079 8192 14609 19683=true := octet_join (by decide) basis_17_1812 basis_17_1819
private theorem basis_17_1809 : octetBasin 131072 100 7 1983 4096 3178 6561=true := octet_join (by decide) basis_17_1810 basis_17_1811
private theorem basis_17_1821 : octetBasin 131072 100 6 4031 8192 9688 19683=true := by decide
private theorem basis_17_1824 : octetBasin 131072 100 4 8127 32768 43942 177147=true := by decide
private theorem basis_17_1826 : octetBasin 131072 100 3 24511 65536 596321 1594323=true := by decide
private theorem basis_17_1828 : octetBasin 131072 100 2 57279 131072 232247 531441=true := by decide
private theorem basis_17_1829 : octetBasin 131072 100 2 122815 131072 1493903 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1418042) (by decide)
  apply octet_step (z:=448679) (by decide)
  apply octet_step (z:=1277687) (by decide)
  apply octet_step (z:=1212806) (by decide)
  apply octet_step (z:=383741) (by decide)
  apply octet_step (z:=1092770) (by decide)
  apply octet_step (z:=345761) (by decide)
  apply octet_step (z:=328205) (by decide)
  apply octet_step (z:=34616) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1827 : octetBasin 131072 100 3 57279 65536 464494 531441=true := octet_join (by decide) basis_17_1828 basis_17_1829
private theorem basis_17_1825 : octetBasin 131072 100 4 24511 32768 397547 531441=true := octet_join (by decide) basis_17_1826 basis_17_1827
private theorem basis_17_1823 : octetBasin 131072 100 5 8127 16384 87884 177147=true := octet_join (by decide) basis_17_1824 basis_17_1825
private theorem basis_17_1830 : octetBasin 131072 100 5 16319 16384 58819 59049=true := by decide
private theorem basis_17_1822 : octetBasin 131072 100 6 8127 8192 58589 59049=true := octet_join (by decide) basis_17_1823 basis_17_1830
private theorem basis_17_1820 : octetBasin 131072 100 7 4031 4096 19376 19683=true := octet_join (by decide) basis_17_1821 basis_17_1822
private theorem basis_17_1808 : octetBasin 131072 100 8 1983 2048 6356 6561=true := octet_join (by decide) basis_17_1809 basis_17_1820
private theorem basis_17_1752 : octetBasin 131072 100 9 959 1024 6151 6561=true := octet_join (by decide) basis_17_1753 basis_17_1808
private theorem basis_17_1682 : octetBasin 131072 100 10 447 512 5741 6561=true := octet_join (by decide) basis_17_1683 basis_17_1752
private theorem basis_17_1618 : octetBasin 131072 100 11 191 256 1640 2187=true := octet_join (by decide) basis_17_1619 basis_17_1682
private theorem basis_17_1538 : octetBasin 131072 100 12 63 128 364 729=true := octet_join (by decide) basis_17_1539 basis_17_1618
private theorem basis_17_1836 : octetBasin 131072 100 7 127 4096 205 6561=true := by decide
private theorem basis_17_1838 : octetBasin 131072 100 6 2175 8192 15686 59049=true := by decide
private theorem basis_17_1840 : octetBasin 131072 100 5 6271 16384 7535 19683=true := by decide
private theorem basis_17_1842 : octetBasin 131072 100 4 14463 32768 26065 59049=true := by decide
private theorem basis_17_1845 : octetBasin 131072 100 2 30847 131072 125077 531441=true := by decide
private theorem basis_17_1846 : octetBasin 131072 100 2 96383 131072 1172393 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=10015730) (by decide)
  apply octet_step (z:=9507122) (by decide)
  apply octet_step (z:=3008114) (by decide)
  apply octet_step (z:=951787) (by decide)
  apply octet_step (z:=2710367) (by decide)
  apply octet_step (z:=2572732) (by decide)
  apply octet_step (z:=2442089) (by decide)
  apply octet_step (z:=2318078) (by decide)
  apply octet_step (z:=19803284) (by decide)
  apply octet_step (z:=2088629) (by decide)
  apply octet_step (z:=220286) (by decide)
  apply octet_step (z:=627304) (by decide)
  apply octet_step (z:=22054) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1844 : octetBasin 131072 100 3 30847 65536 250154 531441=true := octet_join (by decide) basis_17_1845 basis_17_1846
private theorem basis_17_1847 : octetBasin 131072 100 3 63615 65536 171958 177147=true := by decide
private theorem basis_17_1843 : octetBasin 131072 100 4 30847 32768 166769 177147=true := octet_join (by decide) basis_17_1844 basis_17_1847
private theorem basis_17_1841 : octetBasin 131072 100 5 14463 16384 52130 59049=true := octet_join (by decide) basis_17_1842 basis_17_1843
private theorem basis_17_1839 : octetBasin 131072 100 6 6271 8192 15070 19683=true := octet_join (by decide) basis_17_1840 basis_17_1841
private theorem basis_17_1837 : octetBasin 131072 100 7 2175 4096 10457 19683=true := octet_join (by decide) basis_17_1838 basis_17_1839
private theorem basis_17_1835 : octetBasin 131072 100 8 127 2048 410 6561=true := octet_join (by decide) basis_17_1836 basis_17_1837
private theorem basis_17_1850 : octetBasin 131072 100 6 1151 8192 2768 19683=true := by decide
private theorem basis_17_1853 : octetBasin 131072 100 4 5247 32768 28372 177147=true := by decide
private theorem basis_17_1856 : octetBasin 131072 100 2 21631 131072 263128 1594323=true := by decide
private theorem basis_17_1857 : octetBasin 131072 100 2 87167 131072 3180869 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=335483) (by decide)
  apply octet_step (z:=318448) (by decide)
  apply octet_step (z:=100763) (by decide)
  apply octet_step (z:=286942) (by decide)
  apply octet_step (z:=817118) (by decide)
  apply octet_step (z:=2326877) (by decide)
  apply octet_step (z:=245413) (by decide)
  apply octet_step (z:=232955) (by decide)
  apply octet_step (z:=663380) (by decide)
  apply octet_step (z:=7774) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1855 : octetBasin 131072 100 3 21631 65536 526256 1594323=true := octet_join (by decide) basis_17_1856 basis_17_1857
private theorem basis_17_1858 : octetBasin 131072 100 3 54399 65536 441139 531441=true := by decide
private theorem basis_17_1854 : octetBasin 131072 100 4 21631 32768 350837 531441=true := octet_join (by decide) basis_17_1855 basis_17_1858
private theorem basis_17_1852 : octetBasin 131072 100 5 5247 16384 56744 177147=true := octet_join (by decide) basis_17_1853 basis_17_1854
private theorem basis_17_1862 : octetBasin 131072 100 2 13439 131072 163484 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=155186) (by decide)
  apply octet_step (z:=49103) (by decide)
  apply octet_step (z:=139832) (by decide)
  apply octet_step (z:=44246) (by decide)
  apply octet_step (z:=42002) (by decide)
  apply octet_step (z:=39872) (by decide)
  apply octet_step (z:=1403) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1863 : octetBasin 131072 100 2 78975 131072 320215 531441=true := by decide
private theorem basis_17_1861 : octetBasin 131072 100 3 13439 65536 108989 531441=true := octet_join (by decide) basis_17_1862 basis_17_1863
private theorem basis_17_1864 : octetBasin 131072 100 3 46207 65536 124903 177147=true := by decide
private theorem basis_17_1860 : octetBasin 131072 100 4 13439 32768 72659 177147=true := octet_join (by decide) basis_17_1861 basis_17_1864
private theorem basis_17_1865 : octetBasin 131072 100 4 29823 32768 53744 59049=true := by decide
private theorem basis_17_1859 : octetBasin 131072 100 5 13439 16384 48439 59049=true := octet_join (by decide) basis_17_1860 basis_17_1865
private theorem basis_17_1851 : octetBasin 131072 100 6 5247 8192 37829 59049=true := octet_join (by decide) basis_17_1852 basis_17_1859
private theorem basis_17_1849 : octetBasin 131072 100 7 1151 4096 5536 19683=true := octet_join (by decide) basis_17_1850 basis_17_1851
private theorem basis_17_1868 : octetBasin 131072 100 5 3199 16384 34600 177147=true := by decide
private theorem basis_17_1871 : octetBasin 131072 100 3 11391 65536 277141 1594323=true := by decide
private theorem basis_17_1873 : octetBasin 131072 100 2 44159 131072 1611454 4782969=true := by decide
private theorem basis_17_1874 : octetBasin 131072 100 2 109695 131072 12008816 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1266556) (by decide)
  apply octet_step (z:=1202242) (by decide)
  apply octet_step (z:=380398) (by decide)
  apply octet_step (z:=120361) (by decide)
  apply octet_step (z:=342751) (by decide)
  apply octet_step (z:=976040) (by decide)
  apply octet_step (z:=11438) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1872 : octetBasin 131072 100 3 44159 65536 3222908 4782969=true := octet_join (by decide) basis_17_1873 basis_17_1874
private theorem basis_17_1870 : octetBasin 131072 100 4 11391 32768 554282 1594323=true := octet_join (by decide) basis_17_1871 basis_17_1872
private theorem basis_17_1875 : octetBasin 131072 100 4 27775 32768 450481 531441=true := by decide
private theorem basis_17_1869 : octetBasin 131072 100 5 11391 16384 369521 531441=true := octet_join (by decide) basis_17_1870 basis_17_1875
private theorem basis_17_1867 : octetBasin 131072 100 6 3199 8192 69200 177147=true := octet_join (by decide) basis_17_1868 basis_17_1869
private theorem basis_17_1876 : octetBasin 131072 100 6 7295 8192 52591 59049=true := by decide
private theorem basis_17_1866 : octetBasin 131072 100 7 3199 4096 46133 59049=true := octet_join (by decide) basis_17_1867 basis_17_1876
private theorem basis_17_1848 : octetBasin 131072 100 8 1151 2048 11072 19683=true := octet_join (by decide) basis_17_1849 basis_17_1866
private theorem basis_17_1834 : octetBasin 131072 100 9 127 1024 820 6561=true := octet_join (by decide) basis_17_1835 basis_17_1848
private theorem basis_17_1882 : octetBasin 131072 100 4 639 32768 10381 531441=true := by decide
private theorem basis_17_1885 : octetBasin 131072 100 2 17023 131072 621229 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=196562) (by decide)
  apply octet_step (z:=186583) (by decide)
  apply octet_step (z:=177110) (by decide)
  apply octet_step (z:=168119) (by decide)
  apply octet_step (z:=159583) (by decide)
  apply octet_step (z:=151480) (by decide)
  apply octet_step (z:=15977) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1886 : octetBasin 131072 100 2 82559 131072 9038141 14348907=true := by decide
private theorem basis_17_1884 : octetBasin 131072 100 3 17023 65536 1242458 4782969=true := octet_join (by decide) basis_17_1885 basis_17_1886
private theorem basis_17_1887 : octetBasin 131072 100 3 49791 65536 1211314 1594323=true := by decide
private theorem basis_17_1883 : octetBasin 131072 100 4 17023 32768 828305 1594323=true := octet_join (by decide) basis_17_1884 basis_17_1887
private theorem basis_17_1881 : octetBasin 131072 100 5 639 16384 20762 531441=true := octet_join (by decide) basis_17_1882 basis_17_1883
private theorem basis_17_1889 : octetBasin 131072 100 4 8831 32768 47747 177147=true := by decide
private theorem basis_17_1891 : octetBasin 131072 100 3 25215 65536 204481 531441=true := by decide
private theorem basis_17_1893 : octetBasin 131072 100 2 57983 131072 2115908 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=223163) (by decide)
  apply octet_step (z:=211832) (by decide)
  apply octet_step (z:=67027) (by decide)
  apply octet_step (z:=63625) (by decide)
  apply octet_step (z:=181187) (by decide)
  apply octet_step (z:=171989) (by decide)
  apply octet_step (z:=6047) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1894 : octetBasin 131072 100 2 123519 131072 1502464 1594323=true := by decide
private theorem basis_17_1892 : octetBasin 131072 100 3 57983 65536 1410605 1594323=true := octet_join (by decide) basis_17_1893 basis_17_1894
private theorem basis_17_1890 : octetBasin 131072 100 4 25215 32768 408962 531441=true := octet_join (by decide) basis_17_1891 basis_17_1892
private theorem basis_17_1888 : octetBasin 131072 100 5 8831 16384 95494 177147=true := octet_join (by decide) basis_17_1889 basis_17_1890
private theorem basis_17_1880 : octetBasin 131072 100 6 639 8192 13841 177147=true := octet_join (by decide) basis_17_1881 basis_17_1888
private theorem basis_17_1898 : octetBasin 131072 100 3 4735 65536 12802 177147=true := by decide
private theorem basis_17_1900 : octetBasin 131072 100 2 37503 131072 456191 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=11691701) (by decide)
  apply octet_step (z:=1233110) (by decide)
  apply octet_step (z:=1170494) (by decide)
  apply octet_step (z:=3333170) (by decide)
  apply octet_step (z:=1054637) (by decide)
  apply octet_step (z:=333695) (by decide)
  apply octet_step (z:=2850754) (by decide)
  apply octet_step (z:=2705993) (by decide)
  apply octet_step (z:=2568581) (by decide)
  apply octet_step (z:=812717) (by decide)
  apply octet_step (z:=257150) (by decide)
  apply octet_step (z:=732280) (by decide)
  apply octet_step (z:=231700) (by decide)
  apply octet_step (z:=8146) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1901 : octetBasin 131072 100 2 103039 131072 417784 531441=true := by decide
private theorem basis_17_1899 : octetBasin 131072 100 3 37503 65536 304127 531441=true := octet_join (by decide) basis_17_1900 basis_17_1901
private theorem basis_17_1897 : octetBasin 131072 100 4 4735 32768 25604 177147=true := octet_join (by decide) basis_17_1898 basis_17_1899
private theorem basis_17_1902 : octetBasin 131072 100 4 21119 32768 38059 59049=true := by decide
private theorem basis_17_1896 : octetBasin 131072 100 5 4735 16384 17069 59049=true := octet_join (by decide) basis_17_1897 basis_17_1902
private theorem basis_17_1904 : octetBasin 131072 100 4 12927 32768 209672 531441=true := by decide
private theorem basis_17_1906 : octetBasin 131072 100 3 29311 65536 79232 177147=true := by decide
private theorem basis_17_1908 : octetBasin 131072 100 2 62079 131072 755126 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=716782) (by decide)
  apply octet_step (z:=226795) (by decide)
  apply octet_step (z:=645839) (by decide)
  apply octet_step (z:=1839131) (by decide)
  apply octet_step (z:=15711650) (by decide)
  apply octet_step (z:=4971266) (by decide)
  apply octet_step (z:=1572941) (by decide)
  apply octet_step (z:=497690) (by decide)
  apply octet_step (z:=17497) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1909 : octetBasin 131072 100 2 127615 131072 517429 531441=true := by decide
private theorem basis_17_1907 : octetBasin 131072 100 3 62079 65536 503417 531441=true := octet_join (by decide) basis_17_1908 basis_17_1909
private theorem basis_17_1905 : octetBasin 131072 100 4 29311 32768 158464 177147=true := octet_join (by decide) basis_17_1906 basis_17_1907
private theorem basis_17_1903 : octetBasin 131072 100 5 12927 16384 139781 177147=true := octet_join (by decide) basis_17_1904 basis_17_1905
private theorem basis_17_1895 : octetBasin 131072 100 6 4735 8192 34138 59049=true := octet_join (by decide) basis_17_1896 basis_17_1903
private theorem basis_17_1879 : octetBasin 131072 100 7 639 4096 9227 59049=true := octet_join (by decide) basis_17_1880 basis_17_1895
private theorem basis_17_1910 : octetBasin 131072 100 7 2687 4096 12917 19683=true := by decide
private theorem basis_17_1878 : octetBasin 131072 100 8 639 2048 6151 19683=true := octet_join (by decide) basis_17_1879 basis_17_1910
private theorem basis_17_1915 : octetBasin 131072 100 4 1663 32768 8996 177147=true := by decide
private theorem basis_17_1917 : octetBasin 131072 100 3 18047 65536 439064 1594323=true := by decide
private theorem basis_17_1919 : octetBasin 131072 100 2 50815 131072 618113 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=586727) (by decide)
  apply octet_step (z:=1670800) (by decide)
  apply octet_step (z:=176219) (by decide)
  apply octet_step (z:=501815) (by decide)
  apply octet_step (z:=1429001) (by decide)
  apply octet_step (z:=1356436) (by decide)
  apply octet_step (z:=143063) (by decide)
  apply octet_step (z:=135800) (by decide)
  apply octet_step (z:=42970) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1920 : octetBasin 131072 100 2 116351 131072 471758 531441=true := by decide
private theorem basis_17_1918 : octetBasin 131072 100 3 50815 65536 412075 531441=true := octet_join (by decide) basis_17_1919 basis_17_1920
private theorem basis_17_1916 : octetBasin 131072 100 4 18047 32768 292709 531441=true := octet_join (by decide) basis_17_1917 basis_17_1918
private theorem basis_17_1914 : octetBasin 131072 100 5 1663 16384 17992 177147=true := octet_join (by decide) basis_17_1915 basis_17_1916
private theorem basis_17_1922 : octetBasin 131072 100 4 9855 32768 479546 1594323=true := by decide
private theorem basis_17_1924 : octetBasin 131072 100 3 26239 65536 638354 1594323=true := by decide
private theorem basis_17_1926 : octetBasin 131072 100 2 59007 131072 717758 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=681311) (by decide)
  apply octet_step (z:=646714) (by decide)
  apply octet_step (z:=204626) (by decide)
  apply octet_step (z:=582713) (by decide)
  apply octet_step (z:=553124) (by decide)
  apply octet_step (z:=525041) (by decide)
  apply octet_step (z:=55376) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1927 : octetBasin 131072 100 2 124543 131072 504973 531441=true := by decide
private theorem basis_17_1925 : octetBasin 131072 100 3 59007 65536 478505 531441=true := octet_join (by decide) basis_17_1926 basis_17_1927
private theorem basis_17_1923 : octetBasin 131072 100 4 26239 32768 425569 531441=true := octet_join (by decide) basis_17_1924 basis_17_1925
private theorem basis_17_1921 : octetBasin 131072 100 5 9855 16384 319697 531441=true := octet_join (by decide) basis_17_1922 basis_17_1923
private theorem basis_17_1913 : octetBasin 131072 100 6 1663 8192 35984 177147=true := octet_join (by decide) basis_17_1914 basis_17_1921
private theorem basis_17_1931 : octetBasin 131072 100 3 5759 65536 140129 1594323=true := by decide
private theorem basis_17_1933 : octetBasin 131072 100 2 38527 131072 156215 531441=true := by decide
private theorem basis_17_1934 : octetBasin 131072 100 2 104063 131072 1265807 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1201529) (by decide)
  apply octet_step (z:=3421547) (by decide)
  apply octet_step (z:=3247798) (by decide)
  apply octet_step (z:=3082873) (by decide)
  apply octet_step (z:=8778968) (by decide)
  apply octet_step (z:=2777723) (by decide)
  apply octet_step (z:=2636668) (by decide)
  apply octet_step (z:=2502778) (by decide)
  apply octet_step (z:=791896) (by decide)
  apply octet_step (z:=83521) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1932 : octetBasin 131072 100 3 38527 65536 312430 531441=true := octet_join (by decide) basis_17_1933 basis_17_1934
private theorem basis_17_1930 : octetBasin 131072 100 4 5759 32768 93419 531441=true := octet_join (by decide) basis_17_1931 basis_17_1932
private theorem basis_17_1935 : octetBasin 131072 100 4 22143 32768 119713 177147=true := by decide
private theorem basis_17_1929 : octetBasin 131072 100 5 5759 16384 62279 177147=true := octet_join (by decide) basis_17_1930 basis_17_1935
private theorem basis_17_1936 : octetBasin 131072 100 5 13951 16384 50284 59049=true := by decide
private theorem basis_17_1928 : octetBasin 131072 100 6 5759 8192 41519 59049=true := octet_join (by decide) basis_17_1929 basis_17_1936
private theorem basis_17_1912 : octetBasin 131072 100 7 1663 4096 23989 59049=true := octet_join (by decide) basis_17_1913 basis_17_1928
private theorem basis_17_1939 : octetBasin 131072 100 5 3711 16384 120406 531441=true := by decide
private theorem basis_17_1941 : octetBasin 131072 100 4 11903 32768 579190 1594323=true := by decide
private theorem basis_17_1943 : octetBasin 131072 100 3 28287 65536 6193583 14348907=true := by decide
private theorem basis_17_1945 : octetBasin 131072 100 2 61055 131072 2228006 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=704956) (by decide)
  apply octet_step (z:=669161) (by decide)
  apply octet_step (z:=1905545) (by decide)
  apply octet_step (z:=5426342) (by decide)
  apply octet_step (z:=5150789) (by decide)
  apply octet_step (z:=543248) (by decide)
  apply octet_step (z:=19099) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1946 : octetBasin 131072 100 2 126591 131072 13858472 14348907=true := by decide
private theorem basis_17_1944 : octetBasin 131072 100 3 61055 65536 4456012 4782969=true := octet_join (by decide) basis_17_1945 basis_17_1946
private theorem basis_17_1942 : octetBasin 131072 100 4 28287 32768 4129055 4782969=true := octet_join (by decide) basis_17_1943 basis_17_1944
private theorem basis_17_1940 : octetBasin 131072 100 5 11903 16384 1158380 1594323=true := octet_join (by decide) basis_17_1941 basis_17_1942
private theorem basis_17_1938 : octetBasin 131072 100 6 3711 8192 240812 531441=true := octet_join (by decide) basis_17_1939 basis_17_1940
private theorem basis_17_1947 : octetBasin 131072 100 6 7807 8192 168844 177147=true := by decide
private theorem basis_17_1937 : octetBasin 131072 100 7 3711 4096 160541 177147=true := octet_join (by decide) basis_17_1938 basis_17_1947
private theorem basis_17_1911 : octetBasin 131072 100 8 1663 2048 47978 59049=true := octet_join (by decide) basis_17_1912 basis_17_1937
private theorem basis_17_1877 : octetBasin 131072 100 9 639 1024 12302 19683=true := octet_join (by decide) basis_17_1878 basis_17_1911
private theorem basis_17_1833 : octetBasin 131072 100 10 127 512 1640 6561=true := octet_join (by decide) basis_17_1834 basis_17_1877
private theorem basis_17_1950 : octetBasin 131072 100 8 383 2048 410 2187=true := by decide
private theorem basis_17_1957 : octetBasin 131072 100 2 1407 131072 17131 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=48788) (by decide)
  apply octet_step (z:=5147) (by decide)
  apply octet_step (z:=43982) (by decide)
  apply octet_step (z:=125252) (by decide)
  apply octet_step (z:=13211) (by decide)
  apply octet_step (z:=37624) (by decide)
  apply octet_step (z:=35720) (by decide)
  apply octet_step (z:=1256) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1958 : octetBasin 131072 100 2 66943 131072 2442878 4782969=true := by decide
private theorem basis_17_1956 : octetBasin 131072 100 3 1407 65536 34262 1594323=true := octet_join (by decide) basis_17_1957 basis_17_1958
private theorem basis_17_1959 : octetBasin 131072 100 3 34175 65536 277141 531441=true := by decide
private theorem basis_17_1955 : octetBasin 131072 100 4 1407 32768 22841 531441=true := octet_join (by decide) basis_17_1956 basis_17_1959
private theorem basis_17_1960 : octetBasin 131072 100 4 17791 32768 96187 177147=true := by decide
private theorem basis_17_1954 : octetBasin 131072 100 5 1407 16384 15227 177147=true := octet_join (by decide) basis_17_1955 basis_17_1960
private theorem basis_17_1961 : octetBasin 131072 100 5 9599 16384 34600 59049=true := by decide
private theorem basis_17_1953 : octetBasin 131072 100 6 1407 8192 10151 59049=true := octet_join (by decide) basis_17_1954 basis_17_1961
private theorem basis_17_1962 : octetBasin 131072 100 6 5503 8192 13225 19683=true := by decide
private theorem basis_17_1952 : octetBasin 131072 100 7 1407 4096 6767 19683=true := octet_join (by decide) basis_17_1953 basis_17_1962
private theorem basis_17_1963 : octetBasin 131072 100 7 3455 4096 5536 6561=true := by decide
private theorem basis_17_1951 : octetBasin 131072 100 8 1407 2048 4511 6561=true := octet_join (by decide) basis_17_1952 basis_17_1963
private theorem basis_17_1949 : octetBasin 131072 100 9 383 1024 820 2187=true := octet_join (by decide) basis_17_1950 basis_17_1951
private theorem basis_17_1969 : octetBasin 131072 100 4 895 32768 1615 59049=true := by decide
private theorem basis_17_1972 : octetBasin 131072 100 2 17279 131072 210194 1594323=true := by decide
private theorem basis_17_1973 : octetBasin 131072 100 2 82815 131072 335785 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=2868614) (by decide)
  apply octet_step (z:=907649) (by decide)
  apply octet_step (z:=861560) (by decide)
  apply octet_step (z:=272605) (by decide)
  apply octet_step (z:=86255) (by decide)
  apply octet_step (z:=736883) (by decide)
  apply octet_step (z:=233155) (by decide)
  apply octet_step (z:=221318) (by decide)
  apply octet_step (z:=70028) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1971 : octetBasin 131072 100 3 17279 65536 140129 531441=true := octet_join (by decide) basis_17_1972 basis_17_1973
private theorem basis_17_1974 : octetBasin 131072 100 3 50047 65536 135283 177147=true := by decide
private theorem basis_17_1970 : octetBasin 131072 100 4 17279 32768 93419 177147=true := octet_join (by decide) basis_17_1971 basis_17_1974
private theorem basis_17_1968 : octetBasin 131072 100 5 895 16384 3230 59049=true := octet_join (by decide) basis_17_1969 basis_17_1970
private theorem basis_17_1975 : octetBasin 131072 100 5 9087 16384 10918 19683=true := by decide
private theorem basis_17_1967 : octetBasin 131072 100 6 895 8192 2153 19683=true := octet_join (by decide) basis_17_1968 basis_17_1975
private theorem basis_17_1976 : octetBasin 131072 100 6 4991 8192 35984 59049=true := by decide
private theorem basis_17_1966 : octetBasin 131072 100 7 895 4096 4306 19683=true := octet_join (by decide) basis_17_1967 basis_17_1976
private theorem basis_17_1982 : octetBasin 131072 100 2 2943 131072 35812 1594323=true := by decide
private theorem basis_17_1983 : octetBasin 131072 100 2 68479 131072 2498921 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=2372024) (by decide)
  apply octet_step (z:=250175) (by decide)
  apply octet_step (z:=712415) (by decide)
  apply octet_step (z:=2028716) (by decide)
  apply octet_step (z:=641900) (by decide)
  apply octet_step (z:=609308) (by decide)
  apply octet_step (z:=192790) (by decide)
  apply octet_step (z:=61001) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1981 : octetBasin 131072 100 3 2943 65536 71624 1594323=true := octet_join (by decide) basis_17_1982 basis_17_1983
private theorem basis_17_1984 : octetBasin 131072 100 3 35711 65536 289595 531441=true := by decide
private theorem basis_17_1980 : octetBasin 131072 100 4 2943 32768 47749 531441=true := octet_join (by decide) basis_17_1981 basis_17_1984
private theorem basis_17_1985 : octetBasin 131072 100 4 19327 32768 940409 1594323=true := by decide
private theorem basis_17_1979 : octetBasin 131072 100 5 2943 16384 95498 531441=true := octet_join (by decide) basis_17_1980 basis_17_1985
private theorem basis_17_1986 : octetBasin 131072 100 5 11135 16384 120406 177147=true := by decide
private theorem basis_17_1978 : octetBasin 131072 100 6 2943 8192 63665 177147=true := octet_join (by decide) basis_17_1979 basis_17_1986
private theorem basis_17_1987 : octetBasin 131072 100 6 7039 8192 50746 59049=true := by decide
private theorem basis_17_1977 : octetBasin 131072 100 7 2943 4096 42443 59049=true := octet_join (by decide) basis_17_1978 basis_17_1987
private theorem basis_17_1965 : octetBasin 131072 100 8 895 2048 8612 19683=true := octet_join (by decide) basis_17_1966 basis_17_1977
private theorem basis_17_1992 : octetBasin 131072 100 4 1919 32768 10381 177147=true := by decide
private theorem basis_17_1994 : octetBasin 131072 100 3 18303 65536 148432 531441=true := by decide
private theorem basis_17_1996 : octetBasin 131072 100 2 51071 131072 621229 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=196562) (by decide)
  apply octet_step (z:=186583) (by decide)
  apply octet_step (z:=177110) (by decide)
  apply octet_step (z:=168119) (by decide)
  apply octet_step (z:=159583) (by decide)
  apply octet_step (z:=151480) (by decide)
  apply octet_step (z:=15977) (by decide)
  exact octet_done (by decide)
private theorem basis_17_1997 : octetBasin 131072 100 2 116607 131072 4255172 4782969=true := by decide
private theorem basis_17_1995 : octetBasin 131072 100 3 51071 65536 1242458 1594323=true := octet_join (by decide) basis_17_1996 basis_17_1997
private theorem basis_17_1993 : octetBasin 131072 100 4 18303 32768 296864 531441=true := octet_join (by decide) basis_17_1994 basis_17_1995
private theorem basis_17_1991 : octetBasin 131072 100 5 1919 16384 20762 177147=true := octet_join (by decide) basis_17_1992 basis_17_1993
private theorem basis_17_1998 : octetBasin 131072 100 5 10111 16384 36445 59049=true := by decide
private theorem basis_17_1990 : octetBasin 131072 100 6 1919 8192 13841 59049=true := octet_join (by decide) basis_17_1991 basis_17_1998
private theorem basis_17_2003 : octetBasin 131072 100 2 6015 131072 24394 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=7721) (by decide)
  apply octet_step (z:=21991) (by decide)
  apply octet_step (z:=62626) (by decide)
  apply octet_step (z:=19817) (by decide)
  apply octet_step (z:=18812) (by decide)
  apply octet_step (z:=17860) (by decide)
  apply octet_step (z:=628) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2004 : octetBasin 131072 100 2 71551 131072 870344 1594323=true := by decide
private theorem basis_17_2002 : octetBasin 131072 100 3 6015 65536 48788 531441=true := octet_join (by decide) basis_17_2003 basis_17_2004
private theorem basis_17_2005 : octetBasin 131072 100 3 38783 65536 104836 177147=true := by decide
private theorem basis_17_2001 : octetBasin 131072 100 4 6015 32768 32525 177147=true := octet_join (by decide) basis_17_2002 basis_17_2005
private theorem basis_17_2006 : octetBasin 131072 100 4 22399 32768 40366 59049=true := by decide
private theorem basis_17_2000 : octetBasin 131072 100 5 6015 16384 21683 59049=true := octet_join (by decide) basis_17_2001 basis_17_2006
private theorem basis_17_2009 : octetBasin 131072 100 3 14207 65536 12802 59049=true := by decide
private theorem basis_17_2011 : octetBasin 131072 100 2 46975 131072 63490 177147=true := by decide
private theorem basis_17_2012 : octetBasin 131072 100 2 112511 131072 456191 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=11691701) (by decide)
  apply octet_step (z:=1233110) (by decide)
  apply octet_step (z:=1170494) (by decide)
  apply octet_step (z:=3333170) (by decide)
  apply octet_step (z:=1054637) (by decide)
  apply octet_step (z:=333695) (by decide)
  apply octet_step (z:=2850754) (by decide)
  apply octet_step (z:=2705993) (by decide)
  apply octet_step (z:=2568581) (by decide)
  apply octet_step (z:=812717) (by decide)
  apply octet_step (z:=257150) (by decide)
  apply octet_step (z:=732280) (by decide)
  apply octet_step (z:=231700) (by decide)
  apply octet_step (z:=8146) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2010 : octetBasin 131072 100 3 46975 65536 126980 177147=true := octet_join (by decide) basis_17_2011 basis_17_2012
private theorem basis_17_2008 : octetBasin 131072 100 4 14207 32768 25604 59049=true := octet_join (by decide) basis_17_2009 basis_17_2010
private theorem basis_17_2013 : octetBasin 131072 100 4 30591 32768 18376 19683=true := by decide
private theorem basis_17_2007 : octetBasin 131072 100 5 14207 16384 17069 19683=true := octet_join (by decide) basis_17_2008 basis_17_2013
private theorem basis_17_1999 : octetBasin 131072 100 6 6015 8192 14455 19683=true := octet_join (by decide) basis_17_2000 basis_17_2007
private theorem basis_17_1989 : octetBasin 131072 100 7 1919 4096 9227 19683=true := octet_join (by decide) basis_17_1990 basis_17_1999
private theorem basis_17_2014 : octetBasin 131072 100 7 3967 4096 6356 6561=true := by decide
private theorem basis_17_1988 : octetBasin 131072 100 8 1919 2048 6151 6561=true := octet_join (by decide) basis_17_1989 basis_17_2014
private theorem basis_17_1964 : octetBasin 131072 100 9 895 1024 5741 6561=true := octet_join (by decide) basis_17_1965 basis_17_1988
private theorem basis_17_1948 : octetBasin 131072 100 10 383 512 1640 2187=true := octet_join (by decide) basis_17_1949 basis_17_1964
private theorem basis_17_1832 : octetBasin 131072 100 11 127 256 1093 2187=true := octet_join (by decide) basis_17_1833 basis_17_1948
private theorem basis_17_2018 : octetBasin 131072 100 8 255 2048 820 6561=true := by decide
private theorem basis_17_2024 : octetBasin 131072 100 3 1279 65536 10381 531441=true := by decide
private theorem basis_17_2026 : octetBasin 131072 100 2 34047 131072 1242458 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=131041) (by decide)
  apply octet_step (z:=373166) (by decide)
  apply octet_step (z:=118073) (by decide)
  apply octet_step (z:=112079) (by decide)
  apply octet_step (z:=319166) (by decide)
  apply octet_step (z:=302960) (by decide)
  apply octet_step (z:=31954) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2027 : octetBasin 131072 100 2 99583 131072 1211314 1594323=true := by decide
private theorem basis_17_2025 : octetBasin 131072 100 3 34047 65536 828305 1594323=true := octet_join (by decide) basis_17_2026 basis_17_2027
private theorem basis_17_2023 : octetBasin 131072 100 4 1279 32768 20762 531441=true := octet_join (by decide) basis_17_2024 basis_17_2025
private theorem basis_17_2028 : octetBasin 131072 100 4 17663 32768 95494 177147=true := by decide
private theorem basis_17_2022 : octetBasin 131072 100 5 1279 16384 13841 177147=true := octet_join (by decide) basis_17_2023 basis_17_2028
private theorem basis_17_2032 : octetBasin 131072 100 2 9471 131072 12802 177147=true := by decide
private theorem basis_17_2033 : octetBasin 131072 100 2 75007 131072 304127 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=7794467) (by decide)
  apply octet_step (z:=822073) (by decide)
  apply octet_step (z:=780329) (by decide)
  apply octet_step (z:=2222113) (by decide)
  apply octet_step (z:=703091) (by decide)
  apply octet_step (z:=222463) (by decide)
  apply octet_step (z:=5701508) (by decide)
  apply octet_step (z:=1803995) (by decide)
  apply octet_step (z:=1712387) (by decide)
  apply octet_step (z:=541811) (by decide)
  apply octet_step (z:=171433) (by decide)
  apply octet_step (z:=1464560) (by decide)
  apply octet_step (z:=463400) (by decide)
  apply octet_step (z:=16292) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2031 : octetBasin 131072 100 3 9471 65536 25604 177147=true := octet_join (by decide) basis_17_2032 basis_17_2033
private theorem basis_17_2034 : octetBasin 131072 100 3 42239 65536 38059 59049=true := by decide
private theorem basis_17_2030 : octetBasin 131072 100 4 9471 32768 17069 59049=true := octet_join (by decide) basis_17_2031 basis_17_2034
private theorem basis_17_2036 : octetBasin 131072 100 3 25855 65536 209672 531441=true := by decide
private theorem basis_17_2038 : octetBasin 131072 100 2 58623 131072 79232 177147=true := by decide
private theorem basis_17_2039 : octetBasin 131072 100 2 124159 131072 503417 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1433564) (by decide)
  apply octet_step (z:=453590) (by decide)
  apply octet_step (z:=430559) (by decide)
  apply octet_step (z:=1226087) (by decide)
  apply octet_step (z:=10474433) (by decide)
  apply octet_step (z:=3314177) (by decide)
  apply octet_step (z:=1048627) (by decide)
  apply octet_step (z:=331793) (by decide)
  apply octet_step (z:=34994) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2037 : octetBasin 131072 100 3 58623 65536 158464 177147=true := octet_join (by decide) basis_17_2038 basis_17_2039
private theorem basis_17_2035 : octetBasin 131072 100 4 25855 32768 139781 177147=true := octet_join (by decide) basis_17_2036 basis_17_2037
private theorem basis_17_2029 : octetBasin 131072 100 5 9471 16384 34138 59049=true := octet_join (by decide) basis_17_2030 basis_17_2035
private theorem basis_17_2021 : octetBasin 131072 100 6 1279 8192 9227 59049=true := octet_join (by decide) basis_17_2022 basis_17_2029
private theorem basis_17_2040 : octetBasin 131072 100 6 5375 8192 12917 19683=true := by decide
private theorem basis_17_2020 : octetBasin 131072 100 7 1279 4096 6151 19683=true := octet_join (by decide) basis_17_2021 basis_17_2040
private theorem basis_17_2045 : octetBasin 131072 100 3 3327 65536 8996 177147=true := by decide
private theorem basis_17_2047 : octetBasin 131072 100 2 36095 131072 439064 1594323=true := by decide
private theorem basis_17_2048 : octetBasin 131072 100 2 101631 131072 412075 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=391151) (by decide)
  apply octet_step (z:=3341600) (by decide)
  apply octet_step (z:=117479) (by decide)
  apply octet_step (z:=334543) (by decide)
  apply octet_step (z:=952667) (by decide)
  apply octet_step (z:=2712872) (by decide)
  apply octet_step (z:=95375) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2046 : octetBasin 131072 100 3 36095 65536 292709 531441=true := octet_join (by decide) basis_17_2047 basis_17_2048
private theorem basis_17_2044 : octetBasin 131072 100 4 3327 32768 17992 177147=true := octet_join (by decide) basis_17_2045 basis_17_2046
private theorem basis_17_2050 : octetBasin 131072 100 3 19711 65536 479546 1594323=true := by decide
private theorem basis_17_2052 : octetBasin 131072 100 2 52479 131072 638354 1594323=true := by decide
private theorem basis_17_2053 : octetBasin 131072 100 2 118015 131072 478505 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1362622) (by decide)
  apply octet_step (z:=1293428) (by decide)
  apply octet_step (z:=136417) (by decide)
  apply octet_step (z:=388475) (by decide)
  apply octet_step (z:=368749) (by decide)
  apply octet_step (z:=350027) (by decide)
  apply octet_step (z:=36917) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2051 : octetBasin 131072 100 3 52479 65536 425569 531441=true := octet_join (by decide) basis_17_2052 basis_17_2053
private theorem basis_17_2049 : octetBasin 131072 100 4 19711 32768 319697 531441=true := octet_join (by decide) basis_17_2050 basis_17_2051
private theorem basis_17_2043 : octetBasin 131072 100 5 3327 16384 35984 177147=true := octet_join (by decide) basis_17_2044 basis_17_2049
private theorem basis_17_2054 : octetBasin 131072 100 5 11519 16384 41519 59049=true := by decide
private theorem basis_17_2042 : octetBasin 131072 100 6 3327 8192 23989 59049=true := octet_join (by decide) basis_17_2043 basis_17_2054
private theorem basis_17_2057 : octetBasin 131072 100 4 7423 32768 120406 531441=true := by decide
private theorem basis_17_2059 : octetBasin 131072 100 3 23807 65536 579190 1594323=true := by decide
private theorem basis_17_2061 : octetBasin 131072 100 2 56575 131072 6193583 14348907=true := by decide
private theorem basis_17_2062 : octetBasin 131072 100 2 122111 131072 4456012 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1409912) (by decide)
  apply octet_step (z:=446107) (by decide)
  apply octet_step (z:=1270363) (by decide)
  apply octet_step (z:=3617561) (by decide)
  apply octet_step (z:=3433859) (by decide)
  apply octet_step (z:=362165) (by decide)
  apply octet_step (z:=38198) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2060 : octetBasin 131072 100 3 56575 65536 4129055 4782969=true := octet_join (by decide) basis_17_2061 basis_17_2062
private theorem basis_17_2058 : octetBasin 131072 100 4 23807 32768 1158380 1594323=true := octet_join (by decide) basis_17_2059 basis_17_2060
private theorem basis_17_2056 : octetBasin 131072 100 5 7423 16384 240812 531441=true := octet_join (by decide) basis_17_2057 basis_17_2058
private theorem basis_17_2063 : octetBasin 131072 100 5 15615 16384 168844 177147=true := by decide
private theorem basis_17_2055 : octetBasin 131072 100 6 7423 8192 160541 177147=true := octet_join (by decide) basis_17_2056 basis_17_2063
private theorem basis_17_2041 : octetBasin 131072 100 7 3327 4096 47978 59049=true := octet_join (by decide) basis_17_2042 basis_17_2055
private theorem basis_17_2019 : octetBasin 131072 100 8 1279 2048 12302 19683=true := octet_join (by decide) basis_17_2020 basis_17_2041
private theorem basis_17_2017 : octetBasin 131072 100 9 255 1024 1640 6561=true := octet_join (by decide) basis_17_2018 basis_17_2019
private theorem basis_17_2068 : octetBasin 131072 100 5 767 16384 2768 59049=true := by decide
private theorem basis_17_2072 : octetBasin 131072 100 2 8959 131072 108989 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=103457) (by decide)
  apply octet_step (z:=32735) (by decide)
  apply octet_step (z:=93221) (by decide)
  apply octet_step (z:=29497) (by decide)
  apply octet_step (z:=28001) (by decide)
  apply octet_step (z:=26581) (by decide)
  apply octet_step (z:=935) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2073 : octetBasin 131072 100 2 74495 131072 302050 531441=true := by decide
private theorem basis_17_2071 : octetBasin 131072 100 3 8959 65536 72659 531441=true := octet_join (by decide) basis_17_2072 basis_17_2073
private theorem basis_17_2074 : octetBasin 131072 100 3 41727 65536 112793 177147=true := by decide
private theorem basis_17_2070 : octetBasin 131072 100 4 8959 32768 48439 177147=true := octet_join (by decide) basis_17_2071 basis_17_2074
private theorem basis_17_2076 : octetBasin 131072 100 3 25343 65536 205519 531441=true := by decide
private theorem basis_17_2078 : octetBasin 131072 100 2 58111 131072 2120579 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=223655) (by decide)
  apply octet_step (z:=636896) (by decide)
  apply octet_step (z:=67175) (by decide)
  apply octet_step (z:=573884) (by decide)
  apply octet_step (z:=544745) (by decide)
  apply octet_step (z:=1551251) (by decide)
  apply octet_step (z:=490826) (by decide)
  apply octet_step (z:=155303) (by decide)
  apply octet_step (z:=442253) (by decide)
  apply octet_step (z:=15548) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2079 : octetBasin 131072 100 2 123647 131072 1504021 1594323=true := by decide
private theorem basis_17_2077 : octetBasin 131072 100 3 58111 65536 1413719 1594323=true := octet_join (by decide) basis_17_2078 basis_17_2079
private theorem basis_17_2075 : octetBasin 131072 100 4 25343 32768 411038 531441=true := octet_join (by decide) basis_17_2076 basis_17_2077
private theorem basis_17_2069 : octetBasin 131072 100 5 8959 16384 96878 177147=true := octet_join (by decide) basis_17_2070 basis_17_2075
private theorem basis_17_2067 : octetBasin 131072 100 6 767 8192 5536 59049=true := octet_join (by decide) basis_17_2068 basis_17_2069
private theorem basis_17_2080 : octetBasin 131072 100 6 4863 8192 105182 177147=true := by decide
private theorem basis_17_2066 : octetBasin 131072 100 7 767 4096 11072 59049=true := octet_join (by decide) basis_17_2067 basis_17_2080
private theorem basis_17_2083 : octetBasin 131072 100 5 2815 16384 3383 19683=true := by decide
private theorem basis_17_2085 : octetBasin 131072 100 4 11007 32768 19837 59049=true := by decide
private theorem basis_17_2087 : octetBasin 131072 100 3 27391 65536 222128 531441=true := by decide
private theorem basis_17_2089 : octetBasin 131072 100 2 60159 131072 81308 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=77183) (by decide)
  apply octet_step (z:=659380) (by decide)
  apply octet_step (z:=69545) (by decide)
  apply octet_step (z:=594134) (by decide)
  apply octet_step (z:=563966) (by decide)
  apply octet_step (z:=4817960) (by decide)
  apply octet_step (z:=169382) (by decide)
  apply octet_step (z:=160784) (by decide)
  apply octet_step (z:=5653) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2090 : octetBasin 131072 100 2 125695 131072 509645 531441=true := by decide
private theorem basis_17_2088 : octetBasin 131072 100 3 60159 65536 162616 177147=true := octet_join (by decide) basis_17_2089 basis_17_2090
private theorem basis_17_2086 : octetBasin 131072 100 4 27391 32768 148085 177147=true := octet_join (by decide) basis_17_2087 basis_17_2088
private theorem basis_17_2084 : octetBasin 131072 100 5 11007 16384 39674 59049=true := octet_join (by decide) basis_17_2085 basis_17_2086
private theorem basis_17_2082 : octetBasin 131072 100 6 2815 8192 6766 19683=true := octet_join (by decide) basis_17_2083 basis_17_2084
private theorem basis_17_2093 : octetBasin 131072 100 4 6911 32768 112103 531441=true := by decide
private theorem basis_17_2095 : octetBasin 131072 100 3 23295 65536 188912 531441=true := by decide
private theorem basis_17_2097 : octetBasin 131072 100 2 56063 131072 75772 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=215783) (by decide)
  apply octet_step (z:=614479) (by decide)
  apply octet_step (z:=583276) (by decide)
  apply octet_step (z:=553661) (by decide)
  apply octet_step (z:=525548) (by decide)
  apply octet_step (z:=166288) (by decide)
  apply octet_step (z:=17540) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2098 : octetBasin 131072 100 2 121599 131072 493037 531441=true := by decide
private theorem basis_17_2096 : octetBasin 131072 100 3 56063 65536 151544 177147=true := octet_join (by decide) basis_17_2097 basis_17_2098
private theorem basis_17_2094 : octetBasin 131072 100 4 23295 32768 125941 177147=true := octet_join (by decide) basis_17_2095 basis_17_2096
private theorem basis_17_2092 : octetBasin 131072 100 5 6911 16384 74735 177147=true := octet_join (by decide) basis_17_2093 basis_17_2094
private theorem basis_17_2100 : octetBasin 131072 100 4 15103 32768 27218 59049=true := by decide
private theorem basis_17_2102 : octetBasin 131072 100 3 31487 65536 85114 177147=true := by decide
private theorem basis_17_2104 : octetBasin 131072 100 2 64255 131072 781595 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=6677153) (by decide)
  apply octet_step (z:=6338081) (by decide)
  apply octet_step (z:=2005409) (by decide)
  apply octet_step (z:=1903574) (by decide)
  apply octet_step (z:=1806911) (by decide)
  apply octet_step (z:=5145464) (by decide)
  apply octet_step (z:=1628059) (by decide)
  apply octet_step (z:=4636156) (by decide)
  apply octet_step (z:=13202189) (by decide)
  apply octet_step (z:=1392419) (by decide)
  apply octet_step (z:=146857) (by decide)
  apply octet_step (z:=1254608) (by decide)
  apply octet_step (z:=44108) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2105 : octetBasin 131072 100 2 129791 131072 526252 531441=true := by decide
private theorem basis_17_2103 : octetBasin 131072 100 3 64255 65536 521063 531441=true := octet_join (by decide) basis_17_2104 basis_17_2105
private theorem basis_17_2101 : octetBasin 131072 100 4 31487 32768 170228 177147=true := octet_join (by decide) basis_17_2102 basis_17_2103
private theorem basis_17_2099 : octetBasin 131072 100 5 15103 16384 54436 59049=true := octet_join (by decide) basis_17_2100 basis_17_2101
private theorem basis_17_2091 : octetBasin 131072 100 6 6911 8192 49823 59049=true := octet_join (by decide) basis_17_2092 basis_17_2099
private theorem basis_17_2081 : octetBasin 131072 100 7 2815 4096 13532 19683=true := octet_join (by decide) basis_17_2082 basis_17_2091
private theorem basis_17_2065 : octetBasin 131072 100 8 767 2048 7381 19683=true := octet_join (by decide) basis_17_2066 basis_17_2081
private theorem basis_17_2108 : octetBasin 131072 100 6 1791 8192 12917 59049=true := by decide
private theorem basis_17_2112 : octetBasin 131072 100 3 5887 65536 47747 531441=true := by decide
private theorem basis_17_2114 : octetBasin 131072 100 2 38655 131072 1410605 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=148775) (by decide)
  apply octet_step (z:=141221) (by decide)
  apply octet_step (z:=134054) (by decide)
  apply octet_step (z:=127250) (by decide)
  apply octet_step (z:=120791) (by decide)
  apply octet_step (z:=114659) (by decide)
  apply octet_step (z:=4031) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2115 : octetBasin 131072 100 2 104191 131072 1267363 1594323=true := by decide
private theorem basis_17_2113 : octetBasin 131072 100 3 38655 65536 940403 1594323=true := octet_join (by decide) basis_17_2114 basis_17_2115
private theorem basis_17_2111 : octetBasin 131072 100 4 5887 32768 95494 531441=true := octet_join (by decide) basis_17_2112 basis_17_2113
private theorem basis_17_2117 : octetBasin 131072 100 3 22271 65536 541822 1594323=true := by decide
private theorem basis_17_2119 : octetBasin 131072 100 2 55039 131072 6025427 14348907=true := by decide
private theorem basis_17_2120 : octetBasin 131072 100 2 120575 131072 4399960 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=464059) (by decide)
  apply octet_step (z:=440495) (by decide)
  apply octet_step (z:=418127) (by decide)
  apply octet_step (z:=396895) (by decide)
  apply octet_step (z:=376741) (by decide)
  apply octet_step (z:=357614) (by decide)
  apply octet_step (z:=113152) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2118 : octetBasin 131072 100 3 55039 65536 4016951 4782969=true := octet_join (by decide) basis_17_2119 basis_17_2120
private theorem basis_17_2116 : octetBasin 131072 100 4 22271 32768 1083644 1594323=true := octet_join (by decide) basis_17_2117 basis_17_2118
private theorem basis_17_2110 : octetBasin 131072 100 5 5887 16384 190988 531441=true := octet_join (by decide) basis_17_2111 basis_17_2116
private theorem basis_17_2122 : octetBasin 131072 100 4 14079 32768 76118 177147=true := by decide
private theorem basis_17_2124 : octetBasin 131072 100 3 30463 65536 741113 1594323=true := by decide
private theorem basis_17_2126 : octetBasin 131072 100 2 63231 131072 256379 531441=true := by decide
private theorem basis_17_2127 : octetBasin 131072 100 2 128767 131072 1566299 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=4460285) (by decide)
  apply octet_step (z:=12701366) (by decide)
  apply octet_step (z:=12056377) (by decide)
  apply octet_step (z:=11444141) (by decide)
  apply octet_step (z:=3620999) (by decide)
  apply octet_step (z:=1145707) (by decide)
  apply octet_step (z:=1087528) (by decide)
  apply octet_step (z:=38234) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2125 : octetBasin 131072 100 3 63231 65536 512758 531441=true := octet_join (by decide) basis_17_2126 basis_17_2127
private theorem basis_17_2123 : octetBasin 131072 100 4 30463 32768 494075 531441=true := octet_join (by decide) basis_17_2124 basis_17_2125
private theorem basis_17_2121 : octetBasin 131072 100 5 14079 16384 152236 177147=true := octet_join (by decide) basis_17_2122 basis_17_2123
private theorem basis_17_2109 : octetBasin 131072 100 6 5887 8192 127325 177147=true := octet_join (by decide) basis_17_2110 basis_17_2121
private theorem basis_17_2107 : octetBasin 131072 100 7 1791 4096 25834 59049=true := octet_join (by decide) basis_17_2108 basis_17_2109
private theorem basis_17_2133 : octetBasin 131072 100 2 3839 131072 140129 4782969=true := by decide
private theorem basis_17_2134 : octetBasin 131072 100 2 69375 131072 843871 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=801019) (by decide)
  apply octet_step (z:=2281031) (by decide)
  apply octet_step (z:=6495596) (by decide)
  apply octet_step (z:=6165746) (by decide)
  apply octet_step (z:=5852645) (by decide)
  apply octet_step (z:=1851815) (by decide)
  apply octet_step (z:=5273336) (by decide)
  apply octet_step (z:=5005556) (by decide)
  apply octet_step (z:=1583792) (by decide)
  apply octet_step (z:=167042) (by decide)
  apply octet_step (z:=17618) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2132 : octetBasin 131072 100 3 3839 65536 93419 1594323=true := octet_join (by decide) basis_17_2133 basis_17_2134
private theorem basis_17_2135 : octetBasin 131072 100 3 36607 65536 296860 531441=true := by decide
private theorem basis_17_2131 : octetBasin 131072 100 4 3839 32768 62279 531441=true := octet_join (by decide) basis_17_2132 basis_17_2135
private theorem basis_17_2136 : octetBasin 131072 100 4 20223 32768 109333 177147=true := by decide
private theorem basis_17_2130 : octetBasin 131072 100 5 3839 16384 41519 177147=true := octet_join (by decide) basis_17_2131 basis_17_2136
private theorem basis_17_2137 : octetBasin 131072 100 5 12031 16384 390278 531441=true := by decide
private theorem basis_17_2129 : octetBasin 131072 100 6 3839 8192 83038 177147=true := octet_join (by decide) basis_17_2130 basis_17_2137
private theorem basis_17_2141 : octetBasin 131072 100 3 7935 65536 579190 4782969=true := by decide
private theorem basis_17_2143 : octetBasin 131072 100 2 40703 131072 4456012 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1409912) (by decide)
  apply octet_step (z:=446107) (by decide)
  apply octet_step (z:=1270363) (by decide)
  apply octet_step (z:=3617561) (by decide)
  apply octet_step (z:=3433859) (by decide)
  apply octet_step (z:=362165) (by decide)
  apply octet_step (z:=38198) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2144 : octetBasin 131072 100 2 106239 131072 34891397 43046721=true := by
  apply octet_single (by decide)
  apply octet_step (z:=11039858) (by decide)
  apply octet_step (z:=3493081) (by decide)
  apply octet_step (z:=368411) (by decide)
  apply octet_step (z:=3147335) (by decide)
  apply octet_step (z:=8962532) (by decide)
  apply octet_step (z:=2835803) (by decide)
  apply octet_step (z:=8075396) (by decide)
  apply octet_step (z:=2555108) (by decide)
  apply octet_step (z:=808454) (by decide)
  apply octet_step (z:=85267) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2142 : octetBasin 131072 100 3 40703 65536 8912024 14348907=true := octet_join (by decide) basis_17_2143 basis_17_2144
private theorem basis_17_2140 : octetBasin 131072 100 4 7935 32768 1158380 4782969=true := octet_join (by decide) basis_17_2141 basis_17_2142
private theorem basis_17_2145 : octetBasin 131072 100 4 24319 32768 1183288 1594323=true := by decide
private theorem basis_17_2139 : octetBasin 131072 100 5 7935 16384 772253 1594323=true := octet_join (by decide) basis_17_2140 basis_17_2145
private theorem basis_17_2146 : octetBasin 131072 100 5 16127 16384 523138 531441=true := by decide
private theorem basis_17_2138 : octetBasin 131072 100 6 7935 8192 514835 531441=true := octet_join (by decide) basis_17_2139 basis_17_2146
private theorem basis_17_2128 : octetBasin 131072 100 7 3839 4096 166076 177147=true := octet_join (by decide) basis_17_2129 basis_17_2138
private theorem basis_17_2106 : octetBasin 131072 100 8 1791 2048 51668 59049=true := octet_join (by decide) basis_17_2107 basis_17_2128
private theorem basis_17_2064 : octetBasin 131072 100 9 767 1024 14762 19683=true := octet_join (by decide) basis_17_2065 basis_17_2106
private theorem basis_17_2016 : octetBasin 131072 100 10 255 512 3280 6561=true := octet_join (by decide) basis_17_2017 basis_17_2064
private theorem basis_17_2152 : octetBasin 131072 100 5 511 16384 5536 177147=true := by decide
private theorem basis_17_2154 : octetBasin 131072 100 4 8703 32768 423494 1594323=true := by decide
private theorem basis_17_2157 : octetBasin 131072 100 2 25087 131072 305164 1594323=true := by decide
private theorem basis_17_2158 : octetBasin 131072 100 2 90623 131072 3306977 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=9417140) (by decide)
  apply octet_step (z:=993215) (by decide)
  apply octet_step (z:=8485013) (by decide)
  apply octet_step (z:=894905) (by decide)
  apply octet_step (z:=283154) (by decide)
  apply octet_step (z:=268778) (by decide)
  apply octet_step (z:=28349) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2156 : octetBasin 131072 100 3 25087 65536 610328 1594323=true := octet_join (by decide) basis_17_2157 basis_17_2158
private theorem basis_17_2160 : octetBasin 131072 100 2 57855 131072 703745 1594323=true := by decide
private theorem basis_17_2161 : octetBasin 131072 100 2 123391 131072 500302 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=474898) (by decide)
  apply octet_step (z:=450785) (by decide)
  apply octet_step (z:=1283687) (by decide)
  apply octet_step (z:=10966508) (by decide)
  apply octet_step (z:=3469873) (by decide)
  apply octet_step (z:=1097891) (by decide)
  apply octet_step (z:=347381) (by decide)
  apply octet_step (z:=109916) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2159 : octetBasin 131072 100 3 57855 65536 469163 531441=true := octet_join (by decide) basis_17_2160 basis_17_2161
private theorem basis_17_2155 : octetBasin 131072 100 4 25087 32768 406885 531441=true := octet_join (by decide) basis_17_2156 basis_17_2159
private theorem basis_17_2153 : octetBasin 131072 100 5 8703 16384 282329 531441=true := octet_join (by decide) basis_17_2154 basis_17_2155
private theorem basis_17_2151 : octetBasin 131072 100 6 511 8192 11072 177147=true := octet_join (by decide) basis_17_2152 basis_17_2153
private theorem basis_17_2165 : octetBasin 131072 100 3 4607 65536 112103 1594323=true := by decide
private theorem basis_17_2167 : octetBasin 131072 100 2 37375 131072 151544 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=143855) (by decide)
  apply octet_step (z:=1228958) (by decide)
  apply octet_step (z:=1166552) (by decide)
  apply octet_step (z:=369107) (by decide)
  apply octet_step (z:=350365) (by decide)
  apply octet_step (z:=332576) (by decide)
  apply octet_step (z:=11693) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2168 : octetBasin 131072 100 2 102911 131072 1251794 1594323=true := by decide
private theorem basis_17_2166 : octetBasin 131072 100 3 37375 65536 303088 531441=true := octet_join (by decide) basis_17_2167 basis_17_2168
private theorem basis_17_2164 : octetBasin 131072 100 4 4607 32768 74735 531441=true := octet_join (by decide) basis_17_2165 basis_17_2166
private theorem basis_17_2170 : octetBasin 131072 100 3 20991 65536 170228 531441=true := by decide
private theorem basis_17_2172 : octetBasin 131072 100 2 53759 131072 72658 177147=true := by decide
private theorem basis_17_2173 : octetBasin 131072 100 2 119295 131072 483695 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1377400) (by decide)
  apply octet_step (z:=435820) (by decide)
  apply octet_step (z:=413693) (by decide)
  apply octet_step (z:=1178063) (by decide)
  apply octet_step (z:=3354722) (by decide)
  apply octet_step (z:=353819) (by decide)
  apply octet_step (z:=3022676) (by decide)
  apply octet_step (z:=35422) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2171 : octetBasin 131072 100 3 53759 65536 145316 177147=true := octet_join (by decide) basis_17_2172 basis_17_2173
private theorem basis_17_2169 : octetBasin 131072 100 4 20991 32768 113485 177147=true := octet_join (by decide) basis_17_2170 basis_17_2171
private theorem basis_17_2163 : octetBasin 131072 100 5 4607 16384 49823 177147=true := octet_join (by decide) basis_17_2164 basis_17_2169
private theorem basis_17_2174 : octetBasin 131072 100 5 12799 16384 46132 59049=true := by decide
private theorem basis_17_2162 : octetBasin 131072 100 6 4607 8192 33215 59049=true := octet_join (by decide) basis_17_2163 basis_17_2174
private theorem basis_17_2150 : octetBasin 131072 100 7 511 4096 7381 59049=true := octet_join (by decide) basis_17_2151 basis_17_2162
private theorem basis_17_2177 : octetBasin 131072 100 5 2559 16384 83038 531441=true := by decide
private theorem basis_17_2179 : octetBasin 131072 100 4 10751 32768 523138 1594323=true := by decide
private theorem basis_17_2182 : octetBasin 131072 100 2 27135 131072 8912024 43046721=true := by
  apply octet_single (by decide)
  apply octet_step (z:=939941) (by decide)
  apply octet_step (z:=892214) (by decide)
  apply octet_step (z:=2540726) (by decide)
  apply octet_step (z:=2411707) (by decide)
  apply octet_step (z:=2289239) (by decide)
  apply octet_step (z:=724330) (by decide)
  apply octet_step (z:=25465) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2183 : octetBasin 131072 100 2 92671 131072 10145128 14348907=true := by decide
private theorem basis_17_2181 : octetBasin 131072 100 3 27135 65536 5941349 14348907=true := octet_join (by decide) basis_17_2182 basis_17_2183
private theorem basis_17_2184 : octetBasin 131072 100 3 59903 65536 4371934 4782969=true := by decide
private theorem basis_17_2180 : octetBasin 131072 100 4 27135 32768 3960899 4782969=true := octet_join (by decide) basis_17_2181 basis_17_2184
private theorem basis_17_2178 : octetBasin 131072 100 5 10751 16384 1046276 1594323=true := octet_join (by decide) basis_17_2179 basis_17_2180
private theorem basis_17_2176 : octetBasin 131072 100 6 2559 8192 166076 531441=true := octet_join (by decide) basis_17_2177 basis_17_2178
private theorem basis_17_2186 : octetBasin 131072 100 5 6655 16384 71966 177147=true := by decide
private theorem basis_17_2190 : octetBasin 131072 100 2 14847 131072 541822 4782969=true := by decide
private theorem basis_17_2191 : octetBasin 131072 100 2 80383 131072 8799920 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=928118) (by decide)
  apply octet_step (z:=293663) (by decide)
  apply octet_step (z:=836254) (by decide)
  apply octet_step (z:=793790) (by decide)
  apply octet_step (z:=753482) (by decide)
  apply octet_step (z:=238409) (by decide)
  apply octet_step (z:=226304) (by decide)
  apply octet_step (z:=884) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2189 : octetBasin 131072 100 3 14847 65536 1083644 4782969=true := octet_join (by decide) basis_17_2190 basis_17_2191
private theorem basis_17_2192 : octetBasin 131072 100 3 47615 65536 1158376 1594323=true := by decide
private theorem basis_17_2188 : octetBasin 131072 100 4 14847 32768 722429 1594323=true := octet_join (by decide) basis_17_2189 basis_17_2192
private theorem basis_17_2195 : octetBasin 131072 100 2 31231 131072 379898 1594323=true := by decide
private theorem basis_17_2196 : octetBasin 131072 100 2 96767 131072 392353 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=372431) (by decide)
  apply octet_step (z:=1060559) (by decide)
  apply octet_step (z:=3020111) (by decide)
  apply octet_step (z:=2866747) (by decide)
  apply octet_step (z:=907057) (by decide)
  apply octet_step (z:=287000) (by decide)
  apply octet_step (z:=10090) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2194 : octetBasin 131072 100 3 31231 65536 253265 531441=true := octet_join (by decide) basis_17_2195 basis_17_2196
private theorem basis_17_2197 : octetBasin 131072 100 3 63999 65536 1556957 1594323=true := by decide
private theorem basis_17_2193 : octetBasin 131072 100 4 31231 32768 506530 531441=true := octet_join (by decide) basis_17_2194 basis_17_2197
private theorem basis_17_2187 : octetBasin 131072 100 5 14847 16384 481619 531441=true := octet_join (by decide) basis_17_2188 basis_17_2193
private theorem basis_17_2185 : octetBasin 131072 100 6 6655 8192 143932 177147=true := octet_join (by decide) basis_17_2186 basis_17_2187
private theorem basis_17_2175 : octetBasin 131072 100 7 2559 4096 110717 177147=true := octet_join (by decide) basis_17_2176 basis_17_2185
private theorem basis_17_2149 : octetBasin 131072 100 8 511 2048 14762 59049=true := octet_join (by decide) basis_17_2150 basis_17_2175
private theorem basis_17_2202 : octetBasin 131072 100 4 1535 32768 2768 59049=true := by decide
private theorem basis_17_2205 : octetBasin 131072 100 2 17919 131072 72659 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=68971) (by decide)
  apply octet_step (z:=65470) (by decide)
  apply octet_step (z:=62147) (by decide)
  apply octet_step (z:=58994) (by decide)
  apply octet_step (z:=18667) (by decide)
  apply octet_step (z:=53162) (by decide)
  apply octet_step (z:=623) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2206 : octetBasin 131072 100 2 83455 131072 112793 177147=true := by decide
private theorem basis_17_2204 : octetBasin 131072 100 3 17919 65536 48439 177147=true := octet_join (by decide) basis_17_2205 basis_17_2206
private theorem basis_17_2207 : octetBasin 131072 100 3 50687 65536 411038 531441=true := by decide
private theorem basis_17_2203 : octetBasin 131072 100 4 17919 32768 96878 177147=true := octet_join (by decide) basis_17_2204 basis_17_2207
private theorem basis_17_2201 : octetBasin 131072 100 5 1535 16384 5536 59049=true := octet_join (by decide) basis_17_2202 basis_17_2203
private theorem basis_17_2208 : octetBasin 131072 100 5 9727 16384 105182 177147=true := by decide
private theorem basis_17_2200 : octetBasin 131072 100 6 1535 8192 11072 59049=true := octet_join (by decide) basis_17_2201 basis_17_2208
private theorem basis_17_2210 : octetBasin 131072 100 5 5631 16384 6766 19683=true := by decide
private theorem basis_17_2213 : octetBasin 131072 100 3 13823 65536 112103 531441=true := by decide
private theorem basis_17_2215 : octetBasin 131072 100 2 46591 131072 188912 531441=true := by decide
private theorem basis_17_2216 : octetBasin 131072 100 2 112127 131072 151544 177147=true := by
  apply octet_single (by decide)
  apply octet_step (z:=143855) (by decide)
  apply octet_step (z:=1228958) (by decide)
  apply octet_step (z:=1166552) (by decide)
  apply octet_step (z:=369107) (by decide)
  apply octet_step (z:=350365) (by decide)
  apply octet_step (z:=332576) (by decide)
  apply octet_step (z:=11693) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2214 : octetBasin 131072 100 3 46591 65536 125941 177147=true := octet_join (by decide) basis_17_2215 basis_17_2216
private theorem basis_17_2212 : octetBasin 131072 100 4 13823 32768 74735 177147=true := octet_join (by decide) basis_17_2213 basis_17_2214
private theorem basis_17_2218 : octetBasin 131072 100 3 30207 65536 27218 59049=true := by decide
private theorem basis_17_2220 : octetBasin 131072 100 2 62975 131072 85114 177147=true := by decide
private theorem basis_17_2221 : octetBasin 131072 100 2 128511 131072 521063 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=4451435) (by decide)
  apply octet_step (z:=4225387) (by decide)
  apply octet_step (z:=4010818) (by decide)
  apply octet_step (z:=1269049) (by decide)
  apply octet_step (z:=1204607) (by decide)
  apply octet_step (z:=10290928) (by decide)
  apply octet_step (z:=3256118) (by decide)
  apply octet_step (z:=9272312) (by decide)
  apply octet_step (z:=8801459) (by decide)
  apply octet_step (z:=928279) (by decide)
  apply octet_step (z:=293714) (by decide)
  apply octet_step (z:=836405) (by decide)
  apply octet_step (z:=29405) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2219 : octetBasin 131072 100 3 62975 65536 170228 177147=true := octet_join (by decide) basis_17_2220 basis_17_2221
private theorem basis_17_2217 : octetBasin 131072 100 4 30207 32768 54436 59049=true := octet_join (by decide) basis_17_2218 basis_17_2219
private theorem basis_17_2211 : octetBasin 131072 100 5 13823 16384 49823 59049=true := octet_join (by decide) basis_17_2212 basis_17_2217
private theorem basis_17_2209 : octetBasin 131072 100 6 5631 8192 13532 19683=true := octet_join (by decide) basis_17_2210 basis_17_2211
private theorem basis_17_2199 : octetBasin 131072 100 7 1535 4096 7381 19683=true := octet_join (by decide) basis_17_2200 basis_17_2209
private theorem basis_17_2223 : octetBasin 131072 100 6 3583 8192 25834 59049=true := by decide
private theorem basis_17_2225 : octetBasin 131072 100 5 7679 16384 83038 177147=true := by decide
private theorem basis_17_2229 : octetBasin 131072 100 2 15871 131072 579190 4782969=true := by decide
private theorem basis_17_2230 : octetBasin 131072 100 2 81407 131072 8912024 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=939941) (by decide)
  apply octet_step (z:=892214) (by decide)
  apply octet_step (z:=2540726) (by decide)
  apply octet_step (z:=2411707) (by decide)
  apply octet_step (z:=2289239) (by decide)
  apply octet_step (z:=724330) (by decide)
  apply octet_step (z:=25465) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2228 : octetBasin 131072 100 3 15871 65536 1158380 4782969=true := octet_join (by decide) basis_17_2229 basis_17_2230
private theorem basis_17_2231 : octetBasin 131072 100 3 48639 65536 1183288 1594323=true := by decide
private theorem basis_17_2227 : octetBasin 131072 100 4 15871 32768 772253 1594323=true := octet_join (by decide) basis_17_2228 basis_17_2231
private theorem basis_17_2232 : octetBasin 131072 100 4 32255 32768 523138 531441=true := by decide
private theorem basis_17_2226 : octetBasin 131072 100 5 15871 16384 514835 531441=true := octet_join (by decide) basis_17_2227 basis_17_2232
private theorem basis_17_2224 : octetBasin 131072 100 6 7679 8192 166076 177147=true := octet_join (by decide) basis_17_2225 basis_17_2226
private theorem basis_17_2222 : octetBasin 131072 100 7 3583 4096 51668 59049=true := octet_join (by decide) basis_17_2223 basis_17_2224
private theorem basis_17_2198 : octetBasin 131072 100 8 1535 2048 14762 19683=true := octet_join (by decide) basis_17_2199 basis_17_2222
private theorem basis_17_2148 : octetBasin 131072 100 9 511 1024 9841 19683=true := octet_join (by decide) basis_17_2149 basis_17_2198
private theorem basis_17_2237 : octetBasin 131072 100 5 1023 16384 11072 177147=true := by decide
private theorem basis_17_2241 : octetBasin 131072 100 2 9215 131072 112103 1594323=true := by decide
private theorem basis_17_2242 : octetBasin 131072 100 2 74751 131072 303088 531441=true := by
  apply octet_single (by decide)
  apply octet_step (z:=95903) (by decide)
  apply octet_step (z:=819305) (by decide)
  apply octet_step (z:=777701) (by decide)
  apply octet_step (z:=246071) (by decide)
  apply octet_step (z:=700730) (by decide)
  apply octet_step (z:=221717) (by decide)
  apply octet_step (z:=7795) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2240 : octetBasin 131072 100 3 9215 65536 74735 531441=true := octet_join (by decide) basis_17_2241 basis_17_2242
private theorem basis_17_2243 : octetBasin 131072 100 3 41983 65536 113485 177147=true := by decide
private theorem basis_17_2239 : octetBasin 131072 100 4 9215 32768 49823 177147=true := octet_join (by decide) basis_17_2240 basis_17_2243
private theorem basis_17_2244 : octetBasin 131072 100 4 25599 32768 46132 59049=true := by decide
private theorem basis_17_2238 : octetBasin 131072 100 5 9215 16384 33215 59049=true := octet_join (by decide) basis_17_2239 basis_17_2244
private theorem basis_17_2236 : octetBasin 131072 100 6 1023 8192 7381 59049=true := octet_join (by decide) basis_17_2237 basis_17_2238
private theorem basis_17_2247 : octetBasin 131072 100 4 5119 32768 83038 531441=true := by decide
private theorem basis_17_2249 : octetBasin 131072 100 3 21503 65536 523138 1594323=true := by decide
private theorem basis_17_2251 : octetBasin 131072 100 2 54271 131072 5941349 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=626627) (by decide)
  apply octet_step (z:=594809) (by decide)
  apply octet_step (z:=1693817) (by decide)
  apply octet_step (z:=4823414) (by decide)
  apply octet_step (z:=1526159) (by decide)
  apply octet_step (z:=1448660) (by decide)
  apply octet_step (z:=50930) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2252 : octetBasin 131072 100 2 119807 131072 4371934 4782969=true := by decide
private theorem basis_17_2250 : octetBasin 131072 100 3 54271 65536 3960899 4782969=true := octet_join (by decide) basis_17_2251 basis_17_2252
private theorem basis_17_2248 : octetBasin 131072 100 4 21503 32768 1046276 1594323=true := octet_join (by decide) basis_17_2249 basis_17_2250
private theorem basis_17_2246 : octetBasin 131072 100 5 5119 16384 166076 531441=true := octet_join (by decide) basis_17_2247 basis_17_2248
private theorem basis_17_2253 : octetBasin 131072 100 5 13311 16384 143932 177147=true := by decide
private theorem basis_17_2245 : octetBasin 131072 100 6 5119 8192 110717 177147=true := octet_join (by decide) basis_17_2246 basis_17_2253
private theorem basis_17_2235 : octetBasin 131072 100 7 1023 4096 14762 59049=true := octet_join (by decide) basis_17_2236 basis_17_2245
private theorem basis_17_2258 : octetBasin 131072 100 3 3071 65536 74735 1594323=true := by decide
private theorem basis_17_2260 : octetBasin 131072 100 2 35839 131072 145316 531441=true := by decide
private theorem basis_17_2261 : octetBasin 131072 100 2 101375 131072 1233110 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1170494) (by decide)
  apply octet_step (z:=3333170) (by decide)
  apply octet_step (z:=1054637) (by decide)
  apply octet_step (z:=333695) (by decide)
  apply octet_step (z:=2850754) (by decide)
  apply octet_step (z:=2705993) (by decide)
  apply octet_step (z:=2568581) (by decide)
  apply octet_step (z:=812717) (by decide)
  apply octet_step (z:=257150) (by decide)
  apply octet_step (z:=732280) (by decide)
  apply octet_step (z:=231700) (by decide)
  apply octet_step (z:=8146) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2259 : octetBasin 131072 100 3 35839 65536 290632 531441=true := octet_join (by decide) basis_17_2260 basis_17_2261
private theorem basis_17_2257 : octetBasin 131072 100 4 3071 32768 49823 531441=true := octet_join (by decide) basis_17_2258 basis_17_2259
private theorem basis_17_2262 : octetBasin 131072 100 4 19455 32768 105181 177147=true := by decide
private theorem basis_17_2256 : octetBasin 131072 100 5 3071 16384 33215 177147=true := octet_join (by decide) basis_17_2257 basis_17_2262
private theorem basis_17_2264 : octetBasin 131072 100 4 11263 32768 182683 531441=true := by decide
private theorem basis_17_2266 : octetBasin 131072 100 3 27647 65536 2017817 4782969=true := by decide
private theorem basis_17_2268 : octetBasin 131072 100 2 60415 131072 2204651 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=6278093) (by decide)
  apply octet_step (z:=662143) (by decide)
  apply octet_step (z:=5656675) (by decide)
  apply octet_step (z:=596603) (by decide)
  apply octet_step (z:=566308) (by decide)
  apply octet_step (z:=179185) (by decide)
  apply octet_step (z:=18899) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2269 : octetBasin 131072 100 2 125951 131072 1532045 1594323=true := by decide
private theorem basis_17_2267 : octetBasin 131072 100 3 60415 65536 1469767 1594323=true := octet_join (by decide) basis_17_2268 basis_17_2269
private theorem basis_17_2265 : octetBasin 131072 100 4 27647 32768 1345211 1594323=true := octet_join (by decide) basis_17_2266 basis_17_2267
private theorem basis_17_2263 : octetBasin 131072 100 5 11263 16384 365366 531441=true := octet_join (by decide) basis_17_2264 basis_17_2265
private theorem basis_17_2255 : octetBasin 131072 100 6 3071 8192 66430 177147=true := octet_join (by decide) basis_17_2256 basis_17_2263
private theorem basis_17_2271 : octetBasin 131072 100 5 7167 16384 697517 1594323=true := by decide
private theorem basis_17_2273 : octetBasin 131072 100 4 15359 32768 249113 531441=true := by decide
private theorem basis_17_2275 : octetBasin 131072 100 3 31743 65536 2316752 4782969=true := by decide
private theorem basis_17_2277 : octetBasin 131072 100 2 64511 131072 784706 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=248287) (by decide)
  apply octet_step (z:=707039) (by decide)
  apply octet_step (z:=2013407) (by decide)
  apply octet_step (z:=5733494) (by decide)
  apply octet_step (z:=1814114) (by decide)
  apply octet_step (z:=191333) (by decide)
  apply octet_step (z:=20180) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2278 : octetBasin 131072 100 2 130047 131072 4745603 4782969=true := by decide
private theorem basis_17_2276 : octetBasin 131072 100 3 64511 65536 1569412 1594323=true := octet_join (by decide) basis_17_2277 basis_17_2278
private theorem basis_17_2274 : octetBasin 131072 100 4 31743 32768 1544501 1594323=true := octet_join (by decide) basis_17_2275 basis_17_2276
private theorem basis_17_2272 : octetBasin 131072 100 5 15359 16384 498226 531441=true := octet_join (by decide) basis_17_2273 basis_17_2274
private theorem basis_17_2270 : octetBasin 131072 100 6 7167 8192 465011 531441=true := octet_join (by decide) basis_17_2271 basis_17_2272
private theorem basis_17_2254 : octetBasin 131072 100 7 3071 4096 132860 177147=true := octet_join (by decide) basis_17_2255 basis_17_2270
private theorem basis_17_2234 : octetBasin 131072 100 8 1023 2048 29524 59049=true := octet_join (by decide) basis_17_2235 basis_17_2254
private theorem basis_17_2285 : octetBasin 131072 100 2 2047 131072 74735 4782969=true := by decide
private theorem basis_17_2286 : octetBasin 131072 100 2 67583 131072 822073 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=780329) (by decide)
  apply octet_step (z:=2222113) (by decide)
  apply octet_step (z:=703091) (by decide)
  apply octet_step (z:=222463) (by decide)
  apply octet_step (z:=5701508) (by decide)
  apply octet_step (z:=1803995) (by decide)
  apply octet_step (z:=1712387) (by decide)
  apply octet_step (z:=541811) (by decide)
  apply octet_step (z:=171433) (by decide)
  apply octet_step (z:=1464560) (by decide)
  apply octet_step (z:=463400) (by decide)
  apply octet_step (z:=16292) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2284 : octetBasin 131072 100 3 2047 65536 49823 1594323=true := octet_join (by decide) basis_17_2285 basis_17_2286
private theorem basis_17_2287 : octetBasin 131072 100 3 34815 65536 282328 531441=true := by decide
private theorem basis_17_2283 : octetBasin 131072 100 4 2047 32768 33215 531441=true := octet_join (by decide) basis_17_2284 basis_17_2287
private theorem basis_17_2288 : octetBasin 131072 100 4 18431 32768 896807 1594323=true := by decide
private theorem basis_17_2282 : octetBasin 131072 100 5 2047 16384 66430 531441=true := octet_join (by decide) basis_17_2283 basis_17_2288
private theorem basis_17_2291 : octetBasin 131072 100 3 10239 65536 249113 1594323=true := by decide
private theorem basis_17_2293 : octetBasin 131072 100 2 43007 131072 1569412 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=496574) (by decide)
  apply octet_step (z:=471359) (by decide)
  apply octet_step (z:=1342271) (by decide)
  apply octet_step (z:=3822329) (by decide)
  apply octet_step (z:=3628228) (by decide)
  apply octet_step (z:=127555) (by decide)
  apply octet_step (z:=40360) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2294 : octetBasin 131072 100 2 108543 131072 11882690 14348907=true := by decide
private theorem basis_17_2292 : octetBasin 131072 100 3 43007 65536 3138824 4782969=true := octet_join (by decide) basis_17_2293 basis_17_2294
private theorem basis_17_2290 : octetBasin 131072 100 4 10239 32768 498226 1594323=true := octet_join (by decide) basis_17_2291 basis_17_2292
private theorem basis_17_2295 : octetBasin 131072 100 4 26623 32768 3886163 4782969=true := by decide
private theorem basis_17_2289 : octetBasin 131072 100 5 10239 16384 996452 1594323=true := octet_join (by decide) basis_17_2290 basis_17_2295
private theorem basis_17_2281 : octetBasin 131072 100 6 2047 8192 132860 531441=true := octet_join (by decide) basis_17_2282 basis_17_2289
private theorem basis_17_2298 : octetBasin 131072 100 4 6143 32768 33215 177147=true := by decide
private theorem basis_17_2300 : octetBasin 131072 100 3 22527 65536 182683 531441=true := by decide
private theorem basis_17_2302 : octetBasin 131072 100 2 55295 131072 2017817 4782969=true := by decide
private theorem basis_17_2303 : octetBasin 131072 100 2 120831 131072 1469767 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=4185395) (by decide)
  apply octet_step (z:=1324286) (by decide)
  apply octet_step (z:=11313350) (by decide)
  apply octet_step (z:=397735) (by decide)
  apply octet_step (z:=1132616) (by decide)
  apply octet_step (z:=358370) (by decide)
  apply octet_step (z:=12599) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2301 : octetBasin 131072 100 3 55295 65536 1345211 1594323=true := octet_join (by decide) basis_17_2302 basis_17_2303
private theorem basis_17_2299 : octetBasin 131072 100 4 22527 32768 365366 531441=true := octet_join (by decide) basis_17_2300 basis_17_2301
private theorem basis_17_2297 : octetBasin 131072 100 5 6143 16384 66430 177147=true := octet_join (by decide) basis_17_2298 basis_17_2299
private theorem basis_17_2304 : octetBasin 131072 100 5 14335 16384 465011 531441=true := by decide
private theorem basis_17_2296 : octetBasin 131072 100 6 6143 8192 132860 177147=true := octet_join (by decide) basis_17_2297 basis_17_2304
private theorem basis_17_2280 : octetBasin 131072 100 7 2047 4096 88573 177147=true := octet_join (by decide) basis_17_2281 basis_17_2296
private theorem basis_17_2308 : octetBasin 131072 100 4 4095 32768 66430 531441=true := by decide
private theorem basis_17_2311 : octetBasin 131072 100 2 20479 131072 249113 1594323=true := by decide
private theorem basis_17_2312 : octetBasin 131072 100 2 86015 131072 3138824 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=331049) (by decide)
  apply octet_step (z:=942718) (by decide)
  apply octet_step (z:=2684542) (by decide)
  apply octet_step (z:=7644658) (by decide)
  apply octet_step (z:=7256456) (by decide)
  apply octet_step (z:=255110) (by decide)
  apply octet_step (z:=80720) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2310 : octetBasin 131072 100 3 20479 65536 498226 1594323=true := octet_join (by decide) basis_17_2311 basis_17_2312
private theorem basis_17_2313 : octetBasin 131072 100 3 53247 65536 3886163 4782969=true := by decide
private theorem basis_17_2309 : octetBasin 131072 100 4 20479 32768 996452 1594323=true := octet_join (by decide) basis_17_2310 basis_17_2313
private theorem basis_17_2307 : octetBasin 131072 100 5 4095 16384 132860 531441=true := octet_join (by decide) basis_17_2308 basis_17_2309
private theorem basis_17_2316 : octetBasin 131072 100 3 12287 65536 896807 4782969=true := by decide
private theorem basis_17_2318 : octetBasin 131072 100 2 45055 131072 1644146 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=520219) (by decide)
  apply octet_step (z:=4444226) (by decide)
  apply octet_step (z:=1406182) (by decide)
  apply octet_step (z:=444926) (by decide)
  apply octet_step (z:=3801005) (by decide)
  apply octet_step (z:=1202663) (by decide)
  apply octet_step (z:=3424774) (by decide)
  apply octet_step (z:=361207) (by decide)
  apply octet_step (z:=342866) (by decide)
  apply octet_step (z:=976373) (by decide)
  apply octet_step (z:=308933) (by decide)
  apply octet_step (z:=10861) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2319 : octetBasin 131072 100 2 110591 131072 1345210 1594323=true := by decide
private theorem basis_17_2317 : octetBasin 131072 100 3 45055 65536 1096097 1594323=true := octet_join (by decide) basis_17_2318 basis_17_2319
private theorem basis_17_2315 : octetBasin 131072 100 4 12287 32768 597871 1594323=true := octet_join (by decide) basis_17_2316 basis_17_2317
private theorem basis_17_2322 : octetBasin 131072 100 2 28671 131072 3138824 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=331049) (by decide)
  apply octet_step (z:=942718) (by decide)
  apply octet_step (z:=2684542) (by decide)
  apply octet_step (z:=7644658) (by decide)
  apply octet_step (z:=7256456) (by decide)
  apply octet_step (z:=255110) (by decide)
  apply octet_step (z:=80720) (by decide)
  apply octet_step (z:=946) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2323 : octetBasin 131072 100 2 94207 131072 3437759 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=29368676) (by decide)
  apply octet_step (z:=3097478) (by decide)
  apply octet_step (z:=980063) (by decide)
  apply octet_step (z:=930295) (by decide)
  apply octet_step (z:=883055) (by decide)
  apply octet_step (z:=2514640) (by decide)
  apply octet_step (z:=88406) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2321 : octetBasin 131072 100 3 28671 65536 2092549 4782969=true := octet_join (by decide) basis_17_2322 basis_17_2323
private theorem basis_17_2325 : octetBasin 131072 100 2 61439 131072 20178152 43046721=true := by decide
private theorem basis_17_2326 : octetBasin 131072 100 2 126975 131072 13900504 14348907=true := by
  apply octet_single (by decide)
  apply octet_step (z:=4398209) (by decide)
  apply octet_step (z:=4174865) (by decide)
  apply octet_step (z:=440318) (by decide)
  apply octet_step (z:=3761639) (by decide)
  apply octet_step (z:=10711858) (by decide)
  apply octet_step (z:=3389300) (by decide)
  apply octet_step (z:=357466) (by decide)
  apply octet_step (z:=37702) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2324 : octetBasin 131072 100 3 61439 65536 13452101 14348907=true := octet_join (by decide) basis_17_2325 basis_17_2326
private theorem basis_17_2320 : octetBasin 131072 100 4 28671 32768 4185098 4782969=true := octet_join (by decide) basis_17_2321 basis_17_2324
private theorem basis_17_2314 : octetBasin 131072 100 5 12287 16384 1195742 1594323=true := octet_join (by decide) basis_17_2315 basis_17_2320
private theorem basis_17_2306 : octetBasin 131072 100 6 4095 8192 265720 531441=true := octet_join (by decide) basis_17_2307 basis_17_2314
private theorem basis_17_2329 : octetBasin 131072 100 4 8191 32768 1195742 4782969=true := by decide
private theorem basis_17_2332 : octetBasin 131072 100 2 24575 131072 896807 4782969=true := by decide
private theorem basis_17_2333 : octetBasin 131072 100 2 90111 131072 1096097 1594323=true := by
  apply octet_single (by decide)
  apply octet_step (z:=1040438) (by decide)
  apply octet_step (z:=2962817) (by decide)
  apply octet_step (z:=2812364) (by decide)
  apply octet_step (z:=296617) (by decide)
  apply octet_step (z:=2534003) (by decide)
  apply octet_step (z:=801775) (by decide)
  apply octet_step (z:=6849548) (by decide)
  apply octet_step (z:=722414) (by decide)
  apply octet_step (z:=228577) (by decide)
  apply octet_step (z:=650915) (by decide)
  apply octet_step (z:=205955) (by decide)
  apply octet_step (z:=21722) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2331 : octetBasin 131072 100 3 24575 65536 597871 1594323=true := octet_join (by decide) basis_17_2332 basis_17_2333
private theorem basis_17_2335 : octetBasin 131072 100 2 57343 131072 2092549 4782969=true := by
  apply octet_single (by decide)
  apply octet_step (z:=220699) (by decide)
  apply octet_step (z:=1885436) (by decide)
  apply octet_step (z:=5369084) (by decide)
  apply octet_step (z:=15289316) (by decide)
  apply octet_step (z:=4837637) (by decide)
  apply octet_step (z:=510220) (by decide)
  apply octet_step (z:=53813) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2336 : octetBasin 131072 100 2 122879 131072 13452101 14348907=true := by decide
private theorem basis_17_2334 : octetBasin 131072 100 3 57343 65536 4185098 4782969=true := octet_join (by decide) basis_17_2335 basis_17_2336
private theorem basis_17_2330 : octetBasin 131072 100 4 24575 32768 1195742 1594323=true := octet_join (by decide) basis_17_2331 basis_17_2334
private theorem basis_17_2328 : octetBasin 131072 100 5 8191 16384 797161 1594323=true := octet_join (by decide) basis_17_2329 basis_17_2330
private theorem basis_17_2338 : octetBasin 131072 100 4 16383 32768 2391484 4782969=true := by decide
private theorem basis_17_2340 : octetBasin 131072 100 3 32767 65536 7174453 14348907=true := by decide
private theorem basis_17_2342 : octetBasin 131072 100 2 65535 131072 21523360 43046721=true := by decide
private theorem basis_17_2343 : octetBasin 131072 100 2 131071 131072 129140162 129140163=true := by
  apply octet_single (by decide)
  apply octet_step (z:=122582267) (by decide)
  apply octet_step (z:=349072163) (by decide)
  apply octet_step (z:=36816205) (by decide)
  apply octet_step (z:=11648879) (by decide)
  apply octet_step (z:=33172006) (by decide)
  apply octet_step (z:=10495831) (by decide)
  apply octet_step (z:=3320947) (by decide)
  apply octet_step (z:=1050769) (by decide)
  apply octet_step (z:=332471) (by decide)
  apply octet_step (z:=315589) (by decide)
  apply octet_step (z:=11095) (by decide)
  exact octet_done (by decide)
private theorem basis_17_2341 : octetBasin 131072 100 3 65535 65536 43046720 43046721=true := octet_join (by decide) basis_17_2342 basis_17_2343
private theorem basis_17_2339 : octetBasin 131072 100 4 32767 32768 14348906 14348907=true := octet_join (by decide) basis_17_2340 basis_17_2341
private theorem basis_17_2337 : octetBasin 131072 100 5 16383 16384 4782968 4782969=true := octet_join (by decide) basis_17_2338 basis_17_2339
private theorem basis_17_2327 : octetBasin 131072 100 6 8191 8192 1594322 1594323=true := octet_join (by decide) basis_17_2328 basis_17_2337
private theorem basis_17_2305 : octetBasin 131072 100 7 4095 4096 531440 531441=true := octet_join (by decide) basis_17_2306 basis_17_2327
private theorem basis_17_2279 : octetBasin 131072 100 8 2047 2048 177146 177147=true := octet_join (by decide) basis_17_2280 basis_17_2305
private theorem basis_17_2233 : octetBasin 131072 100 9 1023 1024 59048 59049=true := octet_join (by decide) basis_17_2234 basis_17_2279
private theorem basis_17_2147 : octetBasin 131072 100 10 511 512 19682 19683=true := octet_join (by decide) basis_17_2148 basis_17_2233
private theorem basis_17_2015 : octetBasin 131072 100 11 255 256 6560 6561=true := octet_join (by decide) basis_17_2016 basis_17_2147
private theorem basis_17_1831 : octetBasin 131072 100 12 127 128 2186 2187=true := octet_join (by decide) basis_17_1832 basis_17_2015
private theorem basis_17_1537 : octetBasin 131072 100 13 63 64 728 729=true := octet_join (by decide) basis_17_1538 basis_17_1831
private theorem basis_17_1193 : octetBasin 131072 100 14 31 32 242 243=true := octet_join (by decide) basis_17_1194 basis_17_1537
private theorem basis_17_823 : octetBasin 131072 100 15 15 16 80 81=true := octet_join (by decide) basis_17_824 basis_17_1193
private theorem basis_17_373 : octetBasin 131072 100 16 7 8 26 27=true := octet_join (by decide) basis_17_374 basis_17_823
private theorem basis_17_5 : octetBasin 131072 100 17 3 4 8 9=true := octet_join (by decide) basis_17_6 basis_17_373
private theorem basis_17_3 : octetBasin 131072 100 18 1 2 2 3=true := octet_join (by decide) basis_17_4 basis_17_5
private theorem basis_17_1 : octetBasin 131072 100 19 0 1 0 1=true := octet_join (by decide) basis_17_2 basis_17_3
theorem basin131072 {n : ℕ} (p:0<n) (lo:n<131072) : ∃j,Collatz.iterate j n=1 := octetBasin_basin basis_17_1 n p lo
end CollatzLib.CycleShape
