import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_00101_14:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 14)):=
 E3FixedWidthCompiler.certified _ (by decide) 19484 [92,3440,14912,5622,3891,2001,20208,23074,20408,5859,32187,5279,19428,10338,31986] [17728,31074,25964,21205,19841,19464,12676,18369,25105,3508,23228,17183,6362,11340,10278] (by decide)
theorem basis_00101_15:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 15)):=
 E3FixedWidthCompiler.certified _ (by decide) 8343 [12053,13274,8532,6551,4142,11911,8596,7726,9689,6656,660,7767,8239,2777] [6340,14542,16189,13118,176,15259,6225,6165,8266,9680,3542,10390,2318,474] (by decide)
theorem basis_00101_16:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 16)):=
 E3FixedWidthCompiler.certified _ (by decide) 32142 [24192,23693,14322,23738,3984,25137,29873,13427,6412,13393,12533,6167,15617,31973,22613] [31229,17357,5381,31239,28274,16717,1599,18624,10053,5884,6792,23816,17620,7543,3570] (by decide)
theorem basis_00101_17:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 17)):=
 E3FixedWidthCompiler.certified _ (by decide) 23097 [636,39448,24122,47516,8002,12230,20743,53007,9207,11197,8655,57934,40066,39191,61702,25454] [35378,43860,28531,64801,65225,46295,46363,11235,8457,45631,8546,57454,37644,55212,9017,7646] (by decide)
theorem basis_00101_19:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 19)):=
 E3FixedWidthCompiler.certified _ (by decide) 11439 [10740,4684,6030,9857,15793,423,12070,13216,11003,869,15534,4450,107,5838] [4865,10291,15007,6486,6589,6658,9554,5101,1366,7340,7132,3420,5889,2720] (by decide)
theorem basis_00101_20:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 20)):=
 E3FixedWidthCompiler.certified _ (by decide) 8348 [461,32552,11788,14376,28169,3069,1567,4338,21108,32422,28320,1697,22847,32409,8692] [1981,13906,23921,2942,24782,9518,8690,11773,20386,7558,2294,22599,27939,2338,23256] (by decide)
theorem basis_00101_22:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 22)):=
 E3FixedWidthCompiler.certified _ (by decide) 32544 [20828,22558,16290,21500,12112,26417,13278,3353,6945,11788,29934,26447,28017,27121,22017] [18775,22858,15503,970,7976,15183,19016,6682,26677,8540,10778,31540,11627,8473,17236] (by decide)
theorem basis_00101_23:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 23)):=
 E3FixedWidthCompiler.certified _ (by decide) 9932 [56688,24506,11314,819,8916,1914,37602,44395,3975,47188,46221,26681,16615,40640,8590,43278] [19082,20037,21033,32139,34712,44810,52522,47804,15495,1515,64003,15116,51195,45797,35651,16816] (by decide)
theorem basis_00101_24:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 24)):=
 E3FixedWidthCompiler.certified _ (by decide) 6484 [8460,24621,11525,13780,23714,2567,27100,9527,5781,17236,8951,10614,18164,29020,693] [14377,13317,23385,2594,6850,5098,679,16548,20201,1997,4007,15785,23885,29346,25897] (by decide)
theorem basis_00101_25:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 25)):=
 E3FixedWidthCompiler.certified _ (by decide) 59588 [58094,48384,21773,15247,31790,16507,60426,10532,6053,63598,25999,22593,61966,43015,64408,42864] [39083,18217,10269,44145,28761,12685,63833,14990,13588,39459,210,16631,57947,39928,15445,64411] (by decide)
theorem basis_00101_26:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 26)):=
 E3FixedWidthCompiler.certified _ (by decide) 115691 [96727,31104,107939,1828,29283,26704,94494,21479,86974,44918,21277,82300,107669,18956,32539,32863,46080] [7576,65067,56267,9315,128764,121838,122005,77647,6390,71939,83810,51808,73202,126178,19057,127176,4626] (by decide)
theorem basis_00101_28:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 28)):=
 E3FixedWidthCompiler.certified _ (by decide) 64 [8127,5011,1394,6255,6882,7478,1639,3431,2828,322,5746,3985,3780] [1955,4599,57,1312,2228,6017,1241,7743,5111,7325,7473,4010,2926] (by decide)
theorem dispatch_00101_1 (g:Nat)(h:g∈([14,15,16,17,19,20,22,23,24,25,26,28]:List Nat)):E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_00101_14
 · exact basis_00101_15
 · exact basis_00101_16
 · exact basis_00101_17
 · exact basis_00101_19
 · exact basis_00101_20
 · exact basis_00101_22
 · exact basis_00101_23
 · exact basis_00101_24
 · exact basis_00101_25
 · exact basis_00101_26
 · exact basis_00101_28
end E3PureBasis
