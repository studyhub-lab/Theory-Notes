import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_10010_1:E3AllLengths.bound (saturated 2 [1,0,0,1,0] (digits 4 1)):=
 E3FixedWidthCompiler.certified _ (by decide) 64 [4031,128,1953,2731,586,3460,3412,2211,3532,3193,2122,3543] [3371,152,1127,1233,98,3448,1521,1523,677,1113,1705,73] (by decide)
theorem basis_10010_2:E3AllLengths.bound (saturated 2 [1,0,0,1,0] (digits 4 2)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [8063,256,3909,1861,3166,917,2747,4863,4831,6961,5297,924,4706] [7683,3242,6845,5667,967,384,698,474,472,1665,143,12,6347] (by decide)
theorem basis_10010_3:E3AllLengths.bound (saturated 2 [1,0,0,1,0] (digits 4 3)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [3967,2256,413,1646,3990,1425,3553,2879,2895,3164,569,3472] [2496,1747,2864,2781,170,98,328,550,2179,1523,457,480] (by decide)
theorem basis_10010_4:E3AllLengths.bound (saturated 2 [1,0,0,1,0] (digits 4 4)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,5338,5354,7183,3663,5769,5745,5215,6416,4691,7612,7390,4989] [7908,6367,3843,505,6003,6005,4346,4453,4944,400,3562,1793,4466] (by decide)
theorem basis_10010_5:E3AllLengths.bound (saturated 2 [1,0,0,1,0] (digits 4 5)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,13101,2252,3270,7421,4895,6941,3586,12913,16144,7254,6519,4578,2352] [9722,15112,10530,15332,10537,10143,13416,1689,3717,7003,224,15208,11192,13724] (by decide)
theorem basis_10010_6:E3AllLengths.bound (saturated 2 [1,0,0,1,0] (digits 4 6)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,6979,1761,5107,1958,6935,117,4499,4948,3776,2305,7853,7792] [8181,2929,850,5901,3361,1540,3665,4314,6547,2269,5680,7157,2559] (by decide)
theorem basis_10010_7:E3AllLengths.bound (saturated 2 [1,0,0,1,0] (digits 4 7)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,2486,15474,4984,1639,6049,15515,7369,3150,2814,10367,3225,11038,9982] [7041,16180,1488,4643,15907,8096,7994,2428,1291,2576,8687,7426,10649,7917] (by decide)
theorem basis_10010_8:E3AllLengths.bound (saturated 2 [1,0,0,1,0] (digits 4 8)):=
 E3FixedWidthCompiler.certified _ (by decide) 1024 [31743,9218,26326,9729,14712,12953,3847,26350,12636,4027,31222,16630,26258,3324,22141] [31189,32761,24093,31730,18466,13140,19993,23769,12814,1574,17037,27737,11692,32763,735] (by decide)
theorem basis_10010_10:E3AllLengths.bound (saturated 2 [1,0,0,1,0] (digits 4 10)):=
 E3FixedWidthCompiler.certified _ (by decide) 2238 [3059,3845,4177,98,6395,6738,6074,1856,4306,1323,2752,1961,980] [5663,3428,1394,6407,5613,2124,5547,6783,731,7451,6752,1604,1750] (by decide)
theorem basis_10010_11:E3AllLengths.bound (saturated 2 [1,0,0,1,0] (digits 4 11)):=
 E3FixedWidthCompiler.certified _ (by decide) 1840 [847,12483,4304,2158,16213,4579,13222,13483,13492,367,10063,6260,4578,14880] [4128,16162,6081,259,14400,2390,7058,6795,7728,2903,4933,3096,3689,5956] (by decide)
theorem basis_10010_13:E3AllLengths.bound (saturated 2 [1,0,0,1,0] (digits 4 13)):=
 E3FixedWidthCompiler.certified _ (by decide) 11779 [9602,10868,5922,14113,8647,4347,3120,3978,14136,15062,1986,1857,1808,10129] [15372,15960,7348,8534,7250,8729,14430,3668,4566,15879,6391,7560,4119,600] (by decide)
theorem basis_10010_14:E3AllLengths.bound (saturated 2 [1,0,0,1,0] (digits 4 14)):=
 E3FixedWidthCompiler.certified _ (by decide) 19327 [30980,21576,21898,19356,26015,8418,12709,31313,4764,27680,27864,16130,17275,9854,8332] [1682,25941,1971,21389,13890,14811,18576,4740,16199,16437,4333,6067,5059,9396,14911] (by decide)
theorem dispatch_10010_0 (g:Nat)(h:g∈([1,2,3,4,5,6,7,8,10,11,13,14]:List Nat)):E3AllLengths.bound (saturated 2 [1,0,0,1,0] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_10010_1
 · exact basis_10010_2
 · exact basis_10010_3
 · exact basis_10010_4
 · exact basis_10010_5
 · exact basis_10010_6
 · exact basis_10010_7
 · exact basis_10010_8
 · exact basis_10010_10
 · exact basis_10010_11
 · exact basis_10010_13
 · exact basis_10010_14
end E3PureBasis
