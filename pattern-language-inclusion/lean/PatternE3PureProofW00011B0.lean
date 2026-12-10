import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_00011_2:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 2)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [8063,256,6979,4379,7924,4455,8016,5473,3815,2903,1887,6082,1178] [4446,4183,541,282,5031,591,4807,7744,7746,5510,4842,5616,5054] (by decide)
theorem basis_00011_3:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 3)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [3967,331,1308,2588,3682,3432,2581,1717,21,825,3333,3788] [1611,2954,2284,1539,644,86,3282,3363,2609,1928,2941,1736] (by decide)
theorem basis_00011_4:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 4)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,1474,5476,2740,4403,4338,5883,4173,4545,6809,7288,2371,5557] [1491,7552,1384,5233,3713,2375,5498,3628,7861,5910,1748,1321,8069] (by decide)
theorem basis_00011_5:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 5)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,2465,11120,10286,3599,9505,5276,6415,1044,13425,3103,2167,10609,1428] [10999,5201,3318,5061,16099,6501,3910,8504,56,15091,2534,10339,13245,159] (by decide)
theorem basis_00011_6:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 6)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,296,4393,6467,5396,491,2401,3481,3525,6260,2642,6902,3735] [6546,7321,7279,1351,4415,1349,2455,3262,3862,6695,5332,5376,6548] (by decide)
theorem basis_00011_7:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 7)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,4344,13887,5611,15025,10656,5743,524,14784,9381,2375,12810,15453,7083] [14038,10972,9049,9177,1883,1850,12256,15190,1713,7926,7658,3316,10746,10495] (by decide)
theorem basis_00011_8:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 8)):=
 E3FixedWidthCompiler.certified _ (by decide) 1024 [31743,10476,10573,18823,21682,10560,27315,27853,10498,30039,5664,11954,9997,21475,19226] [9636,26352,15153,7857,9119,2242,26576,25510,20166,21,3880,30953,3287,24311,8908] (by decide)
theorem basis_00011_10:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 10)):=
 E3FixedWidthCompiler.certified _ (by decide) 2654 [6049,7090,3495,1284,5360,2125,5497,7749,855,2809,7263,3131,6872] [3154,5583,3310,2290,2280,6337,7868,4018,2882,4437,8084,3810,1683] (by decide)
theorem basis_00011_11:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 11)):=
 E3FixedWidthCompiler.certified _ (by decide) 15518 [4274,9684,339,14237,333,9908,6020,10106,5537,8366,2795,13149,6054,14712] [12664,14533,1846,4780,11595,10373,2130,6867,16254,8075,6793,10560,13319,3799] (by decide)
theorem basis_00011_12:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 12)):=
 E3FixedWidthCompiler.certified _ (by decide) 6315 [5769,1499,1761,2635,5344,1435,600,5020,7482,7182,1484,4264,4809] [7389,650,4637,6161,2120,3967,34,5020,5674,2944,4131,5719,5961] (by decide)
theorem basis_00011_13:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 13)):=
 E3FixedWidthCompiler.certified _ (by decide) 1678 [5327,15277,13979,3010,10480,5925,15108,12559,14960,14384,10700,2847,1435,1078] [5699,7210,14664,11558,7543,1027,10358,16164,2314,11126,14819,3321,5442,10042] (by decide)
theorem basis_00011_14:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 14)):=
 E3FixedWidthCompiler.certified _ (by decide) 27611 [18909,30082,20586,1905,15134,20592,29260,28977,28175,24032,9712,26825,25826,16352,19206] [26018,10263,6000,10349,94,69,31277,24268,8495,358,5088,28285,19269,15872,7526] (by decide)
theorem dispatch_00011_0 (g:Nat)(h:g∈([2,3,4,5,6,7,8,10,11,12,13,14]:List Nat)):E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_00011_2
 · exact basis_00011_3
 · exact basis_00011_4
 · exact basis_00011_5
 · exact basis_00011_6
 · exact basis_00011_7
 · exact basis_00011_8
 · exact basis_00011_10
 · exact basis_00011_11
 · exact basis_00011_12
 · exact basis_00011_13
 · exact basis_00011_14
end E3PureBasis
