import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_10100_1:E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 1)):=
 E3FixedWidthCompiler.certified _ (by decide) 64 [4031,128,637,2017,277,1566,319,445,1154,3470,3169,2169] [2614,168,2439,2946,1576,2938,106,104,1507,1381,426,1254] (by decide)
theorem basis_10100_2:E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 2)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [8063,256,1328,2574,4917,3591,1570,734,1122,7054,1507,6363,1281] [1282,7194,6121,4138,6681,3871,1205,944,946,1525,5376,7572,522] (by decide)
theorem basis_10100_3:E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 3)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [3967,2224,1266,2369,2410,3343,3356,343,1083,2881,3471,2652] [1909,3313,84,1971,3044,3119,1506,1056,374,520,3804,1993] (by decide)
theorem basis_10100_4:E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 4)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,5280,7871,5772,692,7507,3568,3599,3201,3326,8072,5654,4191] [4038,7309,6604,5022,5039,2483,5,5300,5279,1003,1974,2395,3628] (by decide)
theorem basis_10100_5:E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 5)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,381,14080,13049,13055,9874,5156,15655,9489,6879,10747,963,14564,1676] [11428,6877,6853,9716,11806,443,3290,1969,13586,1530,6272,10361,1604,11218] (by decide)
theorem basis_10100_6:E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 6)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,6515,1218,7538,4802,1420,1311,6990,1995,2088,7108,8068,6451] [7176,2773,4727,7471,1479,925,4098,4986,5547,5512,7170,2329,2462] (by decide)
theorem basis_10100_7:E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 7)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,7326,1732,10849,10762,10772,2231,8819,8072,2465,6707,1243,13475,5869] [2934,1884,707,9356,8483,16344,5990,13799,9980,834,8262,9975,12326,1335] (by decide)
theorem basis_10100_8:E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 8)):=
 E3FixedWidthCompiler.certified _ (by decide) 1024 [31743,10823,13663,17865,13045,12917,27008,18466,23357,10598,20034,10778,2916,11517,31454] [4338,17078,32500,32267,18749,14808,20786,48,26923,16899,11881,863,12590,4789,22232] (by decide)
theorem basis_10100_10:E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 10)):=
 E3FixedWidthCompiler.certified _ (by decide) 2610 [3411,4688,7581,6082,618,4930,4810,7487,4960,3362,3058,3468,4831] [1703,7557,1301,3985,5106,7333,3057,420,3669,7723,396,6018,7505] (by decide)
theorem basis_10100_11:E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 11)):=
 E3FixedWidthCompiler.certified _ (by decide) 14499 [2836,6244,15251,13565,13317,484,9471,6593,13365,5685,9403,9416,15061,11072] [3423,12762,13781,12240,971,731,12693,8013,9630,9354,4842,2915,12690,10122] (by decide)
theorem basis_10100_13:E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 13)):=
 E3FixedWidthCompiler.certified _ (by decide) 6946 [9203,8315,13503,7009,13050,9562,5957,8312,11217,15885,5266,13400,1754,5056] [15776,15650,12067,2227,9179,1700,138,8587,10350,341,4936,14983,7532,6288] (by decide)
theorem basis_10100_14:E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 14)):=
 E3FixedWidthCompiler.certified _ (by decide) 4011 [20594,5258,29536,30541,5186,4529,5235,5714,18597,23362,29810,3348,2472,18528,13674] [1305,12766,8429,1254,28916,30141,26901,28129,25065,28772,21667,5829,30702,20642,20987] (by decide)
theorem dispatch_10100_0 (g:Nat)(h:g∈([1,2,3,4,5,6,7,8,10,11,13,14]:List Nat)):E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_10100_1
 · exact basis_10100_2
 · exact basis_10100_3
 · exact basis_10100_4
 · exact basis_10100_5
 · exact basis_10100_6
 · exact basis_10100_7
 · exact basis_10100_8
 · exact basis_10100_10
 · exact basis_10100_11
 · exact basis_10100_13
 · exact basis_10100_14
end E3PureBasis
