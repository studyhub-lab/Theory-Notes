import PatternE3BothEnds
namespace E3FourCopies
open PatlangInclusionDepth E3BoundaryCylinder E3BothEnds
def L (a:Fin 3)(q:List (Sym Bool)) : List (Sym Bool) :=
 if a=2 then .var 100::.var 101::q else if a=1 then .var 101::q else q
def R (b:Fin 3)(q:List (Sym Bool)) : List (Sym Bool) :=
 if b=2 then q++[.var 102,.var 103] else if b=1 then q++[.var 102] else q
theorem peelL (a:Fin 3)(q:List (Sym Bool))(u:100∉patVars q)(v:101∉patVars q)
    (h:E3AllLengths.bound (L 2 q)):E3AllLengths.bound (L a q):=by
  have one:=erase_fresh_left (.var 101::q) 100 (by simp [patVars,u]) h
  have zero:=erase_fresh_left q 101 v one
  fin_cases a <;> first | exact zero | exact one | exact h
theorem peelR (b:Fin 3)(q:List (Sym Bool))(u:102∉patVars q)(v:103∉patVars q)
    (h:E3AllLengths.bound (R 2 q)):E3AllLengths.bound (R b q):=by
  have two:E3AllLengths.bound ((q++[.var 102])++[.var 103]):=by simpa [R,List.append_assoc] using h
  have one:=erase_fresh_right (q++[.var 102]) 103 (by simp [patVars_append,patVars,v]) two
  have zero:=erase_fresh_right q 102 u one
  fin_cases b <;> first | exact zero | exact one | exact h
def gap (z:Nat)(m:Fin 3):List (Sym Bool):=if m=2 then [.var z,.var (z+1)] else if m=1 then [.var z] else []
def inner (i j k:Fin 3):List (Sym Bool):=[.var 0]++gap 2 i++[.var 0]++gap 4 j++[.var 0]++gap 6 k++[.var 0]
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
theorem maxends (i j k:Fin 3):E3AllLengths.bound (L 2 (R 2 (inner i j k))):=by
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact E3ShortMatcher.proven _ (by decide) 16 [1007,32,819,483,177,105,712,876,478,435] [371,902,53,76,789,791,285,628,406,112] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 16 [2031,1843,1507,1201,1129,1736,876,1355,1459,399,1046] [170,465,27,1516,677,408,929,1264,217,1522,1482] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 16 [4079,3891,3249,1129,1736,876,3403,1459,1934,3094,484,558] [2409,233,2352,3485,1869,204,411,632,2386,3013,742,2367] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 1507 [1201,1129,1736,1355,1478,198,1046,1166,875,825,1911] [1467,2005,373,850,1046,1246,195,1924,769,1767,817] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 3891 [3555,1129,1736,2447,1478,2246,3513,1166,875,484,2873,1245] [184,1774,1016,2169,416,3689,3958,1075,1951,2788,2711,3384] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 7987 [7651,5225,1736,5110,7499,6543,1478,6342,3094,875,484,6969,6007] [4646,7088,5476,7631,4166,4495,6010,3153,6195,2924,3711,4638,1170] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 3555 [1129,1736,3403,1459,1478,3094,875,484,1406,558,1665,1474] [234,1485,2064,880,276,3694,1944,3354,3362,925,2867,1668] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 7651 [5225,1736,5110,7499,6543,1478,3094,875,484,6969,4654,4917,1546] [6150,7617,3684,3069,3893,8030,6504,5291,3343,5493,959,3993,1669] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 15843 [5225,5110,7499,9670,14534,3094,875,8676,11208,15888,6007,12846,13109,8167] [11227,8885,1830,6714,1412,15984,15650,13204,3792,12540,7245,4624,149,6106] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 64 [1983,1843,1507,1201,1129,1736,876,1355,1459,399,198] [170,465,287,1490,677,408,929,1230,217,1484,1264] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 3891 [3555,3249,1129,3550,1459,2447,1934,1478,2246,3513,1166,558] [1440,590,2797,1563,214,2441,1666,1548,1049,89,988,1605] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 7987 [7651,3249,1459,6543,6030,6342,3513,1166,484,2993,7696,7859,7001] [6926,6418,2331,4546,1359,6044,7012,6528,4480,1962,5160,2196,5818] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 3891 [3555,1736,3403,1459,2447,1934,1478,1406,2993,558,1665,1474] [911,695,2112,3182,197,161,3043,3274,310,2029,3965,2863] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 7987 [7651,3249,1736,4972,1459,6543,6030,1166,484,6969,3016,2993,7696] [7857,5825,1725,1558,1786,2477,7152,5635,4573,2824,4823,1806,6677] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 16179 [15843,3249,13164,1459,6543,6030,9670,14534,3094,8676,11185,15888,13109,7859] [14457,14192,8755,4540,13406,10482,3487,1226,12283,15626,7618,6273,10872,2865] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 7987 [7651,3249,7499,1459,6030,1478,3513,1166,484,3016,5502,2993,4654] [1011,5478,7112,4576,7392,1041,226,5620,4514,2551,4183,1230,6341] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 16179 [15843,3249,13164,6543,6030,3094,8676,11185,15888,12846,7859,4333,12986,3201] [14543,2799,1115,8618,14680,6490,8849,12035,10874,13515,8010,4950,14886,377] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 32563 [32227,7499,22927,22414,14534,25060,27592,27569,15888,5570,7859,983,4333,6288,15897] [5906,11077,21681,22034,18591,27448,25191,10099,14633,3466,32485,25713,29267,29980,28486] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 128 [3967,3891,3555,3249,1736,876,3403,1459,2447,2246,1166,2873] [1190,4051,3074,2348,341,4090,1325,1682,2983,748,3837,1276] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 7987 [7651,3249,5225,7499,6543,6342,1166,875,2993,5570,7859,7001,1215] [3047,7190,5127,2738,224,6983,5273,4604,5628,1412,4474,4769,7568] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 16179 [15843,3249,7499,1459,6030,3094,1166,875,8676,15888,5570,7859,15193,983] [11971,7961,3113,15327,10919,9361,11009,6464,5963,6375,15190,2136,4092,1547] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 7987 [7651,5225,3550,7499,1459,6543,1478,6342,3513,1166,5502,2993,4654] [736,7700,7850,2243,8000,4293,5023,6159,6428,5329,5394,6087,6921] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 16179 [15843,3249,13164,6543,6030,14534,11705,3094,1166,875,8676,15888,12846,13109] [15295,1092,11992,9038,800,6254,15317,2511,12181,12603,8893,10273,8126,3225] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 32563 [32227,21609,22927,26054,14534,17550,875,25060,31545,27569,15888,5570,21725,15895,16609] [25363,23275,7672,6377,112,6497,9898,5355,18358,12848,17154,26753,3842,31197,25391] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 16179 [15843,5225,1459,6543,6030,9670,14534,3094,14845,1166,8676,15161,11208,9857] [616,4867,4167,4372,6470,7476,7154,15622,1357,16307,2583,14292,14574,3467] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 32563 [32227,28126,22927,26054,14534,17550,25060,31545,15888,983,1215,15895,4333,3845,431] [30105,15528,16433,16800,17780,16744,24643,17097,31996,26623,32136,1246,28695,23863,30117] (by decide)
  · exact E3ShortMatcher.proven _ (by decide) 65331 [32227,21609,55695,55182,14534,17550,64313,27569,48656,40627,21725,983,33983,48663,4333,52924] [24230,38626,59716,59413,36886,54008,28478,44968,25573,9392,32439,1197,13132,46612,30809,29745] (by decide)
/-- Every one of the 243 exterior/interior singleton length signatures here, not just 27 inputs. -/
theorem all_five_gaps (a b i j k:Fin 3):E3AllLengths.bound (L a (R b (inner i j k))):=by
  apply peelL
  · fin_cases b <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  · fin_cases b <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have mid:E3AllLengths.bound (L 2 (R 2 (inner i j k))):=maxends i j k
  change E3AllLengths.bound (.var 100::.var 101::R b (inner i j k))
  have two:E3AllLengths.bound (R 2 (L 2 (inner i j k))):=by simpa [L,R] using mid
  have rr:E3AllLengths.bound (R b (L 2 (inner i j k))):=by
    apply peelR _ _ _ _ two
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
    · fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  fin_cases b <;> exact rr
end E3FourCopies