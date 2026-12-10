import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_11000_1:E3AllLengths.bound (saturated 2 [1,1,0,0,0] (digits 4 1)):=
 E3FixedWidthCompiler.certified _ (by decide) 64 [4031,128,708,315,2644,2831,3929,1370,3672,3423,3846,2320] [2390,3101,3174,2763,2557,56,3675,3673,2070,571,1981,1968] (by decide)
theorem basis_11000_2:E3AllLengths.bound (saturated 2 [1,1,0,0,0] (digits 4 2)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [8063,256,1292,3291,718,7728,5674,7723,5809,5664,1653,2718,6421] [7410,429,5441,1005,7698,5114,2608,480,482,7457,5802,7218,7057] (by decide)
theorem basis_11000_3:E3AllLengths.bound (saturated 2 [1,1,0,0,0] (digits 4 3)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [3967,2328,1172,1224,721,1210,1326,2710,1611,1388,3793,1228] [2697,3634,2056,2107,3149,3621,3186,3861,2864,2726,1089,81] (by decide)
theorem basis_11000_4:E3AllLengths.bound (saturated 2 [1,1,0,0,0] (digits 4 4)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,5314,1155,1188,1650,7620,7869,263,4748,2458,7774,7623,4543] [1841,3857,2208,4385,2806,140,3920,956,4841,435,6513,5498,2151] (by decide)
theorem basis_11000_5:E3AllLengths.bound (saturated 2 [1,1,0,0,0] (digits 4 5)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,3012,15513,14037,11667,6486,5466,4853,11568,909,13554,7652,6912,6492] [12579,10143,4032,1983,56,8601,1194,13877,3433,15597,14379,12340,11613,6458] (by decide)
theorem basis_11000_6:E3AllLengths.bound (saturated 2 [1,1,0,0,0] (digits 4 6)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,1547,1422,587,3696,5258,6410,4613,1524,1636,2917,7344,4492] [3787,7898,2540,6506,1057,1132,1785,2219,485,3695,1779,4061,2093] (by decide)
theorem basis_11000_7:E3AllLengths.bound (saturated 2 [1,1,0,0,0] (digits 4 7)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,2901,6895,3400,7379,1734,2599,10316,15691,11300,10191,8733,15865,5036] [7780,5166,1071,10120,12295,7802,537,11091,14344,13477,14699,4191,3718,1476] (by decide)
theorem basis_11000_8:E3AllLengths.bound (saturated 2 [1,1,0,0,0] (digits 4 8)):=
 E3FixedWidthCompiler.certified _ (by decide) 1024 [31743,14887,21159,13932,10909,23541,27305,20450,18789,20192,21526,25627,23423,6455,17702] [6551,22194,9749,16650,17104,14323,789,1944,21554,8569,20049,17249,25873,6041,21350] (by decide)
theorem basis_11000_10:E3AllLengths.bound (saturated 2 [1,1,0,0,0] (digits 4 10)):=
 E3FixedWidthCompiler.certified _ (by decide) 3503 [6824,1552,652,6948,6378,2146,6639,2872,6781,6371,902,3526,6287] [830,8058,6462,302,7119,2199,647,585,6736,7660,400,4859,855] (by decide)
theorem basis_11000_11:E3AllLengths.bound (saturated 2 [1,1,0,0,0] (digits 4 11)):=
 E3FixedWidthCompiler.certified _ (by decide) 14871 [5143,8619,11070,13662,10646,10462,1381,6961,7649,10729,14567,11176,9130,2562] [15043,16018,12669,7311,665,13096,6658,1394,1725,10945,13992,9874,5085,15098] (by decide)
theorem basis_11000_13:E3AllLengths.bound (saturated 2 [1,1,0,0,0] (digits 4 13)):=
 E3FixedWidthCompiler.certified _ (by decide) 15975 [5528,2450,5334,15482,13516,2620,5234,11149,11779,7117,3078,2528,13452,5429] [4325,1308,11046,12448,12350,11568,4112,1618,3727,15189,6087,13694,5894,1430] (by decide)
theorem basis_11000_14:E3AllLengths.bound (saturated 2 [1,1,0,0,0] (digits 4 14)):=
 E3FixedWidthCompiler.certified _ (by decide) 4868 [11310,9000,4498,25543,29498,13026,27602,10582,25450,14128,21757,5367,15609,21457,27751] [31292,2024,32381,15575,12307,11046,12757,4792,6310,23354,3600,13338,214,26968,14143] (by decide)
theorem dispatch_11000_0 (g:Nat)(h:g∈([1,2,3,4,5,6,7,8,10,11,13,14]:List Nat)):E3AllLengths.bound (saturated 2 [1,1,0,0,0] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_11000_1
 · exact basis_11000_2
 · exact basis_11000_3
 · exact basis_11000_4
 · exact basis_11000_5
 · exact basis_11000_6
 · exact basis_11000_7
 · exact basis_11000_8
 · exact basis_11000_10
 · exact basis_11000_11
 · exact basis_11000_13
 · exact basis_11000_14
end E3PureBasis
