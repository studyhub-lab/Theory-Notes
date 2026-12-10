import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_00011_15:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 15)):=
 E3FixedWidthCompiler.certified _ (by decide) 9315 [9044,843,455,2726,9606,5951,5385,15190,7444,5877,10906,2974,3611,14564] [14150,13283,7021,7510,11633,174,5912,780,14465,1329,4006,7500,11822,12268] (by decide)
theorem basis_00011_16:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 16)):=
 E3FixedWidthCompiler.certified _ (by decide) 7630 [2771,20954,32076,10432,2832,2187,13051,20572,19193,30021,30225,10766,9677,12455,27602] [24806,22491,8289,2529,9994,11933,16404,22681,12193,28382,7628,27395,13022,32480,29094] (by decide)
theorem basis_00011_17:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 17)):=
 E3FixedWidthCompiler.certified _ (by decide) 4209 [53659,28109,24919,57878,38057,14477,18258,40481,20532,18307,35724,230,42769,37620,21110,38735] [6762,11543,17839,59456,5332,23304,47636,46826,26973,54787,61270,34873,55532,26324,58577,7980] (by decide)
theorem basis_00011_19:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 19)):=
 E3FixedWidthCompiler.certified _ (by decide) 14636 [6114,93,10796,9939,3920,5159,2683,13993,14757,12257,1253,14959,6598,5255] [402,4329,5502,3364,10668,11670,10211,3510,12595,4011,170,10216,16028,2574] (by decide)
theorem basis_00011_20:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 20)):=
 E3FixedWidthCompiler.certified _ (by decide) 26700 [6826,20978,14508,11688,8569,6472,21317,31054,2357,9050,11130,21774,21162,3646,5210] [22205,16905,5042,19221,27692,2271,6317,32204,12781,7803,20791,3807,29540,20421,7902] (by decide)
theorem basis_00011_22:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 22)):=
 E3FixedWidthCompiler.certified _ (by decide) 29306 [27800,15994,29586,27203,3251,2964,19569,14578,12689,10252,2246,6093,4144,20359,9757] [3077,30238,13605,31137,13592,31834,20360,27935,10088,12230,15354,28449,21455,11048,21721] (by decide)
theorem basis_00011_23:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 23)):=
 E3FixedWidthCompiler.certified _ (by decide) 37732 [44739,18558,54751,9658,54427,31536,43193,21683,6953,26041,6428,45212,51138,7966,38368,16256] [25168,50984,12537,16819,14485,3027,22196,37841,26201,25839,34759,3678,24420,48422,42864,19184] (by decide)
theorem basis_00011_24:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 24)):=
 E3FixedWidthCompiler.certified _ (by decide) 20723 [20759,3732,470,1783,20041,4289,21189,5972,14426,6205,19366,9621,2123,16533,20722] [16384,31741,3475,23026,12800,24713,20625,24502,25148,9383,26142,3055,26230,1398,10580] (by decide)
theorem basis_00011_25:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 25)):=
 E3FixedWidthCompiler.certified _ (by decide) 33555 [22320,41296,10123,21221,22639,53650,9499,28179,15129,44889,42737,38683,44100,41074,59611,49926] [52880,41232,61484,7306,12038,47160,17667,2392,14634,9754,25794,37568,28744,3227,37306,21129] (by decide)
theorem basis_00011_26:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 26)):=
 E3FixedWidthCompiler.certified _ (by decide) 9659 [55460,120772,99599,89009,88850,24279,68074,41120,107344,87136,86853,67836,43661,115959,41549,121628,12392] [23470,4993,7281,124834,128863,114470,91683,128785,127215,52969,49407,49458,73298,77202,60930,92226,124621] (by decide)
theorem basis_00011_28:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 28)):=
 E3FixedWidthCompiler.certified _ (by decide) 64 [8127,7731,1038,2649,186,3411,8101,2396,7901,7751,953,2417,4703] [5626,2663,3839,1483,4077,5710,5470,833,2166,5115,5129,3119,6335] (by decide)
theorem basis_00011_29:E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 29)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [16255,10354,15697,12458,3735,1379,798,6981,4270,8946,13482,8527,15707,12440] [5988,3697,15356,7797,15660,4949,8276,6623,14307,14504,1032,9077,14765,15092] (by decide)
theorem dispatch_00011_1 (g:Nat)(h:g∈([15,16,17,19,20,22,23,24,25,26,28,29]:List Nat)):E3AllLengths.bound (saturated 2 [0,0,0,1,1] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_00011_15
 · exact basis_00011_16
 · exact basis_00011_17
 · exact basis_00011_19
 · exact basis_00011_20
 · exact basis_00011_22
 · exact basis_00011_23
 · exact basis_00011_24
 · exact basis_00011_25
 · exact basis_00011_26
 · exact basis_00011_28
 · exact basis_00011_29
end E3PureBasis
