import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_10001_1:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 1)):=
 E3FixedWidthCompiler.certified _ (by decide) 64 [4031,128,1827,1896,3434,385,3971,3895,660,214,1365,2412] [273,414,2550,1861,3500,862,1990,1988,307,1368,120,1246] (by decide)
theorem basis_10001_2:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 2)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [8063,256,3668,5543,417,5378,2779,6590,1745,3429,1896,6278,411] [6363,3529,58,1169,5338,3474,8041,5467,5465,5838,1190,3262,2381] (by decide)
theorem basis_10001_3:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 3)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [3967,1068,2844,3410,2764,2500,221,3124,3943,670,316,3919] [3157,1629,1965,3702,3959,1910,2745,2413,3255,753,1986,387] (by decide)
theorem basis_10001_4:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 4)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,4792,6536,3702,5853,7612,7817,5753,2498,3982,6588,7734,2078] [5840,1455,107,3235,5900,4963,490,5016,6326,2562,1056,5853,2530] (by decide)
theorem basis_10001_5:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 5)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,9647,9982,1589,7582,5885,13814,11875,1819,12684,11666,15708,7444,11392] [10583,9680,10744,8523,15798,4109,1660,5259,15462,12029,11548,2141,13204,16183] (by decide)
theorem basis_10001_6:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 6)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,5485,4940,2818,3820,4363,2651,7545,6911,2696,1187,2447,4002] [2653,562,1159,7297,7344,4565,5699,220,7271,6799,257,6325,5326] (by decide)
theorem basis_10001_7:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 7)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,5570,14209,15018,11590,4781,4693,10121,14870,14752,4574,16155,1327,3343] [15975,10310,4426,11952,4475,6054,4130,14383,8734,9952,10883,10150,11828,8421] (by decide)
theorem basis_10001_8:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 8)):=
 E3FixedWidthCompiler.certified _ (by decide) 1024 [31743,32273,26850,5618,2715,13350,7736,10598,12537,12772,8366,19645,9205,23778,2572] [30380,12951,17000,11520,26537,27979,20896,8682,32109,13919,15760,9383,13658,10446,7787] (by decide)
theorem basis_10001_10:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 10)):=
 E3FixedWidthCompiler.certified _ (by decide) 233 [5729,254,7643,1277,2255,5726,4004,1859,235,1835,5801,674,4652] [1391,256,4630,446,5755,413,675,1820,3496,3954,1125,4763,3508] (by decide)
theorem basis_10001_11:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 11)):=
 E3FixedWidthCompiler.certified _ (by decide) 4461 [11906,15483,7072,11858,13376,7859,16063,14587,5941,15010,15776,191,7242,11944] [10234,11650,8597,15323,7054,13912,16255,9464,13736,14928,9338,7271,4131,6702] (by decide)
theorem basis_10001_12:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 12)):=
 E3FixedWidthCompiler.certified _ (by decide) 6964 [2397,5862,1986,3293,3729,3327,5707,1795,1792,2588,7585,1680,8101] [6885,7013,3987,3477,4118,6989,6541,1004,6906,7059,6431,4853,3618] (by decide)
theorem basis_10001_13:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 13)):=
 E3FixedWidthCompiler.certified _ (by decide) 2303 [9829,3890,4543,502,12174,3642,4589,9431,13418,1430,8069,11986,8487,4389] [828,12974,15064,14124,2531,9691,15113,11365,14094,12914,7386,790,3861,3515] (by decide)
theorem dispatch_10001_0 (g:Nat)(h:g∈([1,2,3,4,5,6,7,8,10,11,12,13]:List Nat)):E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_10001_1
 · exact basis_10001_2
 · exact basis_10001_3
 · exact basis_10001_4
 · exact basis_10001_5
 · exact basis_10001_6
 · exact basis_10001_7
 · exact basis_10001_8
 · exact basis_10001_10
 · exact basis_10001_11
 · exact basis_10001_12
 · exact basis_10001_13
end E3PureBasis
