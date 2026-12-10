import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_00101_1:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 1)):=
 E3FixedWidthCompiler.certified _ (by decide) 64 [4031,128,1579,742,1446,2270,2249,1085,2975,565,1332,1500] [3943,3010,618,860,1711,3934,2431,2429,2235,3971,3679,1286] (by decide)
theorem basis_00101_2:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 2)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [8063,256,8128,776,1757,7365,1852,627,3621,4910,3291,2988,553] [6681,3299,5499,2786,885,4031,5620,1452,1454,2792,6649,5984,5167] (by decide)
theorem basis_00101_3:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 3)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [3967,2024,2846,1752,2279,626,91,2681,3752,608,2806,3119] [1539,589,1339,4094,109,3043,406,2571,2948,638,3187,2832] (by decide)
theorem basis_00101_4:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 4)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,5133,7204,7042,3278,1657,6418,6413,901,528,4533,3326,274] [1297,5551,502,5159,1455,3519,1236,1080,1648,479,6781,7311,3279] (by decide)
theorem basis_00101_5:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 5)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,4923,14023,5391,11550,4795,1559,6595,10734,11626,487,6440,251,14684] [11325,12943,1229,3357,16134,14718,165,8948,8918,10118,9529,3632,14083,10768] (by decide)
theorem basis_00101_6:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 6)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,1266,6806,7089,2920,6260,5647,5864,386,4871,2566,299,7286] [6064,823,6491,2953,2016,5902,6181,567,6878,3599,4887,2749,467] (by decide)
theorem basis_00101_7:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 7)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,13459,15756,4981,13138,4706,14159,9122,7597,9066,9987,7341,1997,11631] [1865,10400,10684,5293,3965,4561,12608,10093,2304,11523,13685,5251,2065,6044] (by decide)
theorem basis_00101_8:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 8)):=
 E3FixedWidthCompiler.certified _ (by decide) 1024 [31743,31077,14941,17889,15409,26351,6521,21063,18125,23247,4701,15968,10131,26225,12050] [23894,27998,26374,4054,8806,25316,12293,1992,19481,18213,32000,2718,6592,3738,17518] (by decide)
theorem basis_00101_10:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 10)):=
 E3FixedWidthCompiler.certified _ (by decide) 8108 [7854,1055,3194,7399,3185,2233,3579,190,7137,108,1305,83,118] [2306,1398,1027,3168,6934,5377,4305,3121,1399,5562,4272,2263,5706] (by decide)
theorem basis_00101_11:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 11)):=
 E3FixedWidthCompiler.certified _ (by decide) 13370 [750,16045,12760,9707,8935,490,3058,8652,2548,4126,15457,209,4767,4326] [11418,4539,15127,4898,9052,5541,4781,5494,4314,11244,4891,7154,6351,16297] (by decide)
theorem basis_00101_12:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 12)):=
 E3FixedWidthCompiler.certified _ (by decide) 994 [1205,7385,7818,3541,4740,914,1277,5486,8053,3840,7072,773,8160] [7134,6432,3250,2282,4592,6523,2219,6044,4126,7075,7339,455,5196] (by decide)
theorem basis_00101_13:E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 13)):=
 E3FixedWidthCompiler.certified _ (by decide) 7682 [7428,13071,5073,13292,14849,12494,999,14856,4863,312,8525,4496,1989,1543] [4995,11577,7335,4883,8168,7310,5407,14113,16135,3736,8695,7576,12988,8029] (by decide)
theorem dispatch_00101_0 (g:Nat)(h:g∈([1,2,3,4,5,6,7,8,10,11,12,13]:List Nat)):E3AllLengths.bound (saturated 2 [0,0,1,0,1] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_00101_1
 · exact basis_00101_2
 · exact basis_00101_3
 · exact basis_00101_4
 · exact basis_00101_5
 · exact basis_00101_6
 · exact basis_00101_7
 · exact basis_00101_8
 · exact basis_00101_10
 · exact basis_00101_11
 · exact basis_00101_12
 · exact basis_00101_13
end E3PureBasis
