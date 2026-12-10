import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_01100_1:E3AllLengths.bound (saturated 2 [0,1,1,0,0] (digits 4 1)):=
 E3FixedWidthCompiler.certified _ (by decide) 64 [4031,128,887,2173,2726,3727,1457,1118,3541,1392,2194,1148] [578,670,1157,2637,3831,2590,1968,1970,1224,1148,545,2155] (by decide)
theorem basis_01100_2:E3AllLengths.bound (saturated 2 [0,1,1,0,0] (digits 4 2)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [8063,256,7065,598,3424,2360,7183,5570,7344,5261,3922,92,802] [373,8165,599,1523,5138,7673,2601,4511,4509,4638,7160,3130,7977] (by decide)
theorem basis_01100_3:E3AllLengths.bound (saturated 2 [0,1,1,0,0] (digits 4 3)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [3967,2719,1663,280,3389,1707,3987,2492,3937,1614,1156,3047] [2762,954,224,2219,2800,574,1166,3770,3305,1829,1248,3308] (by decide)
theorem basis_01100_4:E3AllLengths.bound (saturated 2 [0,1,1,0,0] (digits 4 4)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,1463,205,4989,1323,5279,907,1212,268,6829,5955,3122,3816] [7586,5692,4682,4938,3056,2331,3602,2786,6230,4726,4575,5470,549] (by decide)
theorem basis_01100_5:E3AllLengths.bound (saturated 2 [0,1,1,0,0] (digits 4 5)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,2062,10833,1455,13340,13686,564,6668,14936,14511,2857,13673,9006,15596] [8731,1751,15445,265,4528,11685,16182,15609,5501,9283,14842,8138,8726,4947] (by decide)
theorem basis_01100_6:E3AllLengths.bound (saturated 2 [0,1,1,0,0] (digits 4 6)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,1450,4889,7398,897,1087,7211,6588,1513,1250,4367,124,2026] [7575,2496,2811,6817,616,657,5461,6352,3574,1367,2338,2302,13] (by decide)
theorem basis_01100_7:E3AllLengths.bound (saturated 2 [0,1,1,0,0] (digits 4 7)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,15250,5348,14862,14878,2509,6402,10885,15840,2668,9285,9677,4067,12209] [7254,143,3090,4562,24,10684,3322,5679,3069,10776,3787,14982,7084,15469] (by decide)
theorem basis_01100_8:E3AllLengths.bound (saturated 2 [0,1,1,0,0] (digits 4 8)):=
 E3FixedWidthCompiler.certified _ (by decide) 1024 [31743,26371,28419,23532,23029,13560,30686,21698,5987,29895,3664,18590,8605,5158,21270] [24652,17819,11862,4372,26948,738,30022,2657,600,6148,25321,6,18735,19610,29459] (by decide)
theorem basis_01100_10:E3AllLengths.bound (saturated 2 [0,1,1,0,0] (digits 4 10)):=
 E3FixedWidthCompiler.certified _ (by decide) 6710 [8080,5466,3987,7098,1616,7475,8161,5339,3111,5477,1858,2779,1704] [3164,6819,2409,1471,3039,5108,5174,6578,5484,7320,3297,3587,5882] (by decide)
theorem basis_01100_11:E3AllLengths.bound (saturated 2 [0,1,1,0,0] (digits 4 11)):=
 E3FixedWidthCompiler.certified _ (by decide) 1691 [12144,7648,13118,9376,2423,3440,9053,10002,4380,9690,1361,5532,8223,1478] [14531,10349,6433,5375,11568,10568,5135,191,12013,719,2495,5547,11693,750] (by decide)
theorem basis_01100_13:E3AllLengths.bound (saturated 2 [0,1,1,0,0] (digits 4 13)):=
 E3FixedWidthCompiler.certified _ (by decide) 8540 [3018,14021,15809,5984,6677,14650,9264,1091,350,7110,15105,5269,9682,10415] [4926,953,4580,12312,15610,15764,5008,5706,11191,9681,9231,8068,9213,697] (by decide)
theorem basis_01100_14:E3AllLengths.bound (saturated 2 [0,1,1,0,0] (digits 4 14)):=
 E3FixedWidthCompiler.certified _ (by decide) 12524 [27770,21971,29149,13060,12193,20243,18553,12163,17204,2125,17855,15571,28339,30938,19156] [4228,30372,25721,29882,32154,30260,16908,22373,30393,24918,8617,21732,8441,18376,28055] (by decide)
theorem dispatch_01100_0 (g:Nat)(h:g∈([1,2,3,4,5,6,7,8,10,11,13,14]:List Nat)):E3AllLengths.bound (saturated 2 [0,1,1,0,0] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_01100_1
 · exact basis_01100_2
 · exact basis_01100_3
 · exact basis_01100_4
 · exact basis_01100_5
 · exact basis_01100_6
 · exact basis_01100_7
 · exact basis_01100_8
 · exact basis_01100_10
 · exact basis_01100_11
 · exact basis_01100_13
 · exact basis_01100_14
end E3PureBasis
