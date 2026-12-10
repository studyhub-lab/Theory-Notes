import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_00110_14:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 14)):=
 E3FixedWidthCompiler.certified _ (by decide) 2501 [23623,14605,11678,22203,27890,30867,1495,30368,29631,26140,931,17622,29581,633,15433] [21693,2654,22742,12151,2119,4889,14417,10599,6232,18244,14557,14980,18200,31067,17573] (by decide)
theorem basis_00110_15:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 15)):=
 E3FixedWidthCompiler.certified _ (by decide) 14312 [5033,628,4853,5628,4792,12776,14779,3190,4631,15207,12129,8829,12509,6731] [9519,16059,235,14879,14882,4314,8143,12458,7964,11763,11731,15897,5507,5938] (by decide)
theorem basis_00110_16:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 16)):=
 E3FixedWidthCompiler.certified _ (by decide) 9695 [27690,25182,11878,9423,16628,3112,17196,7523,14673,17959,15520,31889,6915,30960,7744] [18320,5714,2207,25538,31353,5155,12674,11528,31345,32528,18993,25189,31059,13241,9674] (by decide)
theorem basis_00110_17:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 17)):=
 E3FixedWidthCompiler.certified _ (by decide) 53546 [13209,15889,221,12857,45098,34019,1269,60497,18415,45600,6078,17661,9011,31411,53105,52108] [64645,1434,38853,27826,1389,20314,33781,11676,25295,27448,9132,78,7151,1581,25842,38738] (by decide)
theorem basis_00110_19:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 19)):=
 E3FixedWidthCompiler.certified _ (by decide) 11334 [13170,12068,7745,15451,5381,4442,3657,8572,7982,103,845,1527,342,4494] [15516,10710,4196,5257,11444,1359,4747,3707,1895,14711,12200,15595,5325,10384] (by decide)
theorem basis_00110_20:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 20)):=
 E3FixedWidthCompiler.certified _ (by decide) 27627 [14349,7433,7327,31263,8854,24064,3637,32426,8351,7959,12572,32033,18391,23937,25271] [17782,20466,22041,26450,24463,13862,12348,29712,12914,9012,3678,11402,18918,27190,13120] (by decide)
theorem basis_00110_22:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 22)):=
 E3FixedWidthCompiler.certified _ (by decide) 16605 [12943,13600,21932,16652,1247,12979,14150,502,24325,13220,24154,15110,7281,4596,16749] [32577,29150,28322,9708,22250,7557,8908,16280,13559,8311,29519,22979,20830,30289,641] (by decide)
theorem basis_00110_23:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 23)):=
 E3FixedWidthCompiler.certified _ (by decide) 35838 [13107,21957,52044,43578,51134,59761,59195,26516,17390,46434,30929,60945,44559,53068,64811,54435] [32765,12147,46067,7657,55151,11117,48689,40307,49556,31980,8196,53283,15328,20781,19974,18506] (by decide)
theorem basis_00110_24:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 24)):=
 E3FixedWidthCompiler.certified _ (by decide) 5706 [10201,10967,31414,15530,7691,1979,20503,24466,16883,22932,3286,5592,14538,21606,19198] [29355,23764,12584,29213,17123,14279,29415,26357,19094,14932,21800,92,22827,6613,28326] (by decide)
theorem basis_00110_25:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 25)):=
 E3FixedWidthCompiler.certified _ (by decide) 62785 [50973,28557,64928,1566,4429,56461,21798,57082,8847,54774,15412,32828,52719,23572,3002,17268] [27090,53452,821,34116,54206,56678,52982,28056,59786,31397,3479,6110,15094,56171,8717,29328] (by decide)
theorem basis_00110_26:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 26)):=
 E3FixedWidthCompiler.certified _ (by decide) 116458 [21781,23648,23951,79943,40058,46478,104177,93243,34794,12258,66254,104924,67434,1222,62481,83965,77944] [56109,5433,43403,64157,123000,18392,115986,79219,10941,78377,124317,15018,128549,126573,8852,77146,2345] (by decide)
theorem basis_00110_28:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 28)):=
 E3FixedWidthCompiler.certified _ (by decide) 64 [8127,4396,7565,5152,3776,2865,4163,81,255,579,4773,6041,248] [3599,147,8092,2293,3727,645,425,5375,6811,3228,3576,5515,3804] (by decide)
theorem dispatch_00110_1 (g:Nat)(h:g∈([14,15,16,17,19,20,22,23,24,25,26,28]:List Nat)):E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_00110_14
 · exact basis_00110_15
 · exact basis_00110_16
 · exact basis_00110_17
 · exact basis_00110_19
 · exact basis_00110_20
 · exact basis_00110_22
 · exact basis_00110_23
 · exact basis_00110_24
 · exact basis_00110_25
 · exact basis_00110_26
 · exact basis_00110_28
end E3PureBasis
