import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_01001_1:E3AllLengths.bound (saturated 2 [0,1,0,0,1] (digits 4 1)):=
 E3FixedWidthCompiler.certified _ (by decide) 64 [4031,128,2895,1293,674,3712,115,4034,338,3852,1234,1163] [1509,621,2218,2117,995,1067,579,577,142,1620,1999,441] (by decide)
theorem basis_01001_2:E3AllLengths.bound (saturated 2 [0,1,0,0,1] (digits 4 2)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [8063,256,8045,5765,5894,2285,4998,7439,1010,3390,3231,278,7814] [2089,2099,2055,7641,2102,3627,1006,2480,2482,1394,2528,4114,3252] (by decide)
theorem basis_01001_3:E3AllLengths.bound (saturated 2 [0,1,0,0,1] (digits 4 3)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [3967,2491,851,1311,3201,1598,774,2412,3407,2205,91,3360] [3821,114,1081,187,1015,2682,2407,180,3123,2188,1381,2968] (by decide)
theorem basis_01001_4:E3AllLengths.bound (saturated 2 [0,1,0,0,1] (digits 4 4)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,7214,2930,1944,4316,7614,4850,4427,7461,3337,6831,1564,3118] [1044,1767,577,2677,2667,6966,6148,973,2436,5557,5742,6671,4098] (by decide)
theorem basis_01001_5:E3AllLengths.bound (saturated 2 [0,1,0,0,1] (digits 4 5)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,4768,520,3515,3127,9541,12826,11792,4847,9228,13744,857,6852,7937] [2923,3844,10381,4,2592,4200,11748,3130,9387,9514,5779,1283,7248,6448] (by decide)
theorem basis_01001_6:E3AllLengths.bound (saturated 2 [0,1,0,0,1] (digits 4 6)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,7916,3521,1409,7889,1382,5415,6860,7388,1370,1771,890,6899] [562,4242,5372,7516,4771,6435,1228,7067,7851,2690,6561,1216,1694] (by decide)
theorem basis_01001_7:E3AllLengths.bound (saturated 2 [0,1,0,0,1] (digits 4 7)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,4188,6897,11519,6655,2572,4618,15694,5491,7430,10936,13922,14366,8314] [16117,10204,13694,8173,13700,1531,4679,3595,14456,13603,3899,10931,14449,3882] (by decide)
theorem basis_01001_8:E3AllLengths.bound (saturated 2 [0,1,0,0,1] (digits 4 8)):=
 E3FixedWidthCompiler.certified _ (by decide) 1024 [31743,491,31260,10574,1390,14076,7435,13119,18211,18599,13720,32016,24799,9469,21740] [19536,14241,11735,22659,17949,22561,21506,14609,20166,27410,22660,27286,1890,27179,1796] (by decide)
theorem basis_01001_10:E3AllLengths.bound (saturated 2 [0,1,0,0,1] (digits 4 10)):=
 E3FixedWidthCompiler.certified _ (by decide) 224 [5347,3936,5369,3986,4223,8080,7416,619,1550,2133,7617,2430,1418] [1750,2312,4463,3653,1864,2799,6697,7820,372,8087,1791,1682,2336] (by decide)
theorem basis_01001_11:E3AllLengths.bound (saturated 2 [0,1,0,0,1] (digits 4 11)):=
 E3FixedWidthCompiler.certified _ (by decide) 3354 [8477,1055,13955,8005,13851,5157,15129,7394,15305,11420,740,7246,15965,2497] [1134,4833,253,8687,13605,15692,8379,5342,9766,6478,5664,8887,15173,8932] (by decide)
theorem basis_01001_12:E3AllLengths.bound (saturated 2 [0,1,0,0,1] (digits 4 12)):=
 E3FixedWidthCompiler.certified _ (by decide) 2607 [3953,4574,6459,1564,120,6571,7665,4412,5436,3133,1850,4612,6085] [8116,2201,702,3510,3906,3312,2957,3942,735,1115,384,5399,2940] (by decide)
theorem basis_01001_13:E3AllLengths.bound (saturated 2 [0,1,0,0,1] (digits 4 13)):=
 E3FixedWidthCompiler.certified _ (by decide) 14782 [14017,3715,11199,503,7566,1031,11240,4540,8632,8463,10303,2239,7885,3059] [10385,2461,14363,8455,3169,13916,5426,8234,6410,15652,5639,9527,5553,11306] (by decide)
theorem dispatch_01001_0 (g:Nat)(h:g∈([1,2,3,4,5,6,7,8,10,11,12,13]:List Nat)):E3AllLengths.bound (saturated 2 [0,1,0,0,1] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_01001_1
 · exact basis_01001_2
 · exact basis_01001_3
 · exact basis_01001_4
 · exact basis_01001_5
 · exact basis_01001_6
 · exact basis_01001_7
 · exact basis_01001_8
 · exact basis_01001_10
 · exact basis_01001_11
 · exact basis_01001_12
 · exact basis_01001_13
end E3PureBasis
