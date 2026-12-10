import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_01010_1:E3AllLengths.bound (saturated 2 [0,1,0,1,0] (digits 4 1)):=
 E3FixedWidthCompiler.certified _ (by decide) 64 [4031,128,2257,273,1574,447,3873,3208,1342,1327,1332,2822] [3054,3144,2040,2376,2286,2183,2645,2647,2397,2539,153,2387] (by decide)
theorem basis_01010_2:E3AllLengths.bound (saturated 2 [0,1,0,1,0] (digits 4 2)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [8063,256,2265,4883,1682,3839,5187,5313,7234,3547,7334,155,3615] [767,2849,5408,3985,3663,7003,154,3041,3043,1976,710,959,35] (by decide)
theorem basis_01010_3:E3AllLengths.bound (saturated 2 [0,1,0,1,0] (digits 4 3)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [3967,968,428,2571,1457,797,3939,2868,2539,820,446,2143] [1160,925,3815,2367,1945,3991,2678,1954,2123,2816,1245,640] (by decide)
theorem basis_01010_4:E3AllLengths.bound (saturated 2 [0,1,0,1,0] (digits 4 4)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,2818,188,1118,2472,7153,3645,4554,7778,1770,5866,247,5040] [7743,3487,5128,193,6988,1296,7013,4283,6698,6375,861,5498,1536] (by decide)
theorem basis_01010_5:E3AllLengths.bound (saturated 2 [0,1,0,1,0] (digits 4 5)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,2188,10490,5125,10682,6436,4125,10699,4862,3235,1610,9118,10208,15562] [6638,1956,8325,5889,9751,6802,9723,1409,9711,9698,12638,6117,11743,15961] (by decide)
theorem basis_01010_6:E3AllLengths.bound (saturated 2 [0,1,0,1,0] (digits 4 6)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,4886,5267,7840,1097,21,5297,1314,8097,6924,1857,3681,364] [1967,1874,5834,7939,6114,1814,7903,2740,1703,7604,196,3505,7116] (by decide)
theorem basis_01010_7:E3AllLengths.bound (saturated 2 [0,1,0,1,0] (digits 4 7)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,827,5737,7370,9089,11773,10724,2475,1939,10658,13979,2420,10297,15168] [8033,1008,7706,7100,3073,4126,8106,540,6960,12169,2236,8470,977,1629] (by decide)
theorem basis_01010_8:E3AllLengths.bound (saturated 2 [0,1,0,1,0] (digits 4 8)):=
 E3FixedWidthCompiler.certified _ (by decide) 1024 [31743,27152,26450,13714,19903,26610,19703,12741,30863,3191,10010,12994,6772,3725,14563] [14896,12286,25295,2795,29195,10187,11072,10223,8699,24186,11970,2945,30582,11423,9647] (by decide)
theorem basis_01010_10:E3AllLengths.bound (saturated 2 [0,1,0,1,0] (digits 4 10)):=
 E3FixedWidthCompiler.certified _ (by decide) 4859 [5981,7408,3872,3179,1954,3135,122,3931,6287,5775,3618,6073,2752] [6106,7559,3639,2399,3498,3481,949,2074,6531,6456,4017,5513,1720] (by decide)
theorem basis_01010_11:E3AllLengths.bound (saturated 2 [0,1,0,1,0] (digits 4 11)):=
 E3FixedWidthCompiler.certified _ (by decide) 3913 [2145,5634,15365,7175,7838,13605,2560,7700,13694,977,3926,2771,644,5165] [11950,2544,13068,11411,15553,980,13868,9715,1359,6935,12574,1727,15891,2556] (by decide)
theorem basis_01010_12:E3AllLengths.bound (saturated 2 [0,1,0,1,0] (digits 4 12)):=
 E3FixedWidthCompiler.certified _ (by decide) 2800 [1211,5683,2702,6197,1921,3635,481,5499,5245,6623,3553,8106,6751] [762,6997,1977,1838,3859,5811,614,6090,7532,6310,3107,2147,2113] (by decide)
theorem basis_01010_13:E3AllLengths.bound (saturated 2 [0,1,0,1,0] (digits 4 13)):=
 E3FixedWidthCompiler.certified _ (by decide) 6266 [7810,15603,14459,3084,12224,12597,1441,15912,10819,6521,8072,6646,6657,11843] [1303,5638,14359,790,16286,12946,1023,8720,4369,3828,8448,16333,490,1299] (by decide)
theorem dispatch_01010_0 (g:Nat)(h:g∈([1,2,3,4,5,6,7,8,10,11,12,13]:List Nat)):E3AllLengths.bound (saturated 2 [0,1,0,1,0] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_01010_1
 · exact basis_01010_2
 · exact basis_01010_3
 · exact basis_01010_4
 · exact basis_01010_5
 · exact basis_01010_6
 · exact basis_01010_7
 · exact basis_01010_8
 · exact basis_01010_10
 · exact basis_01010_11
 · exact basis_01010_12
 · exact basis_01010_13
end E3PureBasis
