import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_00110_1:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 1)):=
 E3FixedWidthCompiler.certified _ (by decide) 64 [4031,128,1094,3297,557,2800,1165,1918,82,111,2932,2525] [3557,2131,3090,1520,2387,3668,2712,2714,680,219,1093,3430] (by decide)
theorem basis_00110_2:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 2)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [8063,256,3955,7620,5882,1542,206,2182,5090,2244,1880,1477,95] [5154,5297,2782,2078,2499,4710,5681,3489,3491,7808,3438,7919,709] (by decide)
theorem basis_00110_3:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 3)):=
 E3FixedWidthCompiler.certified _ (by decide) 128 [3967,2181,2380,3396,3225,619,2376,1895,1840,2234,2411,201] [1729,4034,68,1628,90,3395,2205,2286,232,591,1616,1671] (by decide)
theorem basis_00110_4:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 4)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,4476,3329,4987,4190,5426,1400,1801,4822,2770,1921,2624,3798] [838,2363,4071,7089,7178,6836,168,7985,5021,1424,7655,7845,4674] (by decide)
theorem basis_00110_5:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 5)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,6435,7611,4639,2690,4596,3470,1208,1493,519,12799,12800,13717,5549] [5402,9569,12923,7973,15955,14856,6400,11324,6860,14990,3404,2381,9086,11134] (by decide)
theorem basis_00110_6:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 6)):=
 E3FixedWidthCompiler.certified _ (by decide) 256 [7935,7954,4437,2023,2134,2360,3784,1432,549,351,1888,728,2735] [5264,6592,1083,5997,6688,8099,1574,3427,4899,7467,174,4814,3241] (by decide)
theorem basis_00110_7:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 7)):=
 E3FixedWidthCompiler.certified _ (by decide) 512 [15871,11708,10760,15085,4431,13293,15826,10904,5256,15438,12519,11697,15270,7449] [8620,4486,5557,15387,3323,2115,14163,3199,11114,727,13513,11074,1914,5981] (by decide)
theorem basis_00110_8:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 8)):=
 E3FixedWidthCompiler.certified _ (by decide) 1024 [31743,11143,22899,14600,13416,19367,9741,23301,22793,22173,2592,7650,31026,17605,30000] [29970,30411,12617,26170,29705,29752,4548,30039,17199,22259,31872,23115,30468,29906,200] (by decide)
theorem basis_00110_10:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 10)):=
 E3FixedWidthCompiler.certified _ (by decide) 6398 [4312,2426,4601,6388,7971,2930,4943,6958,2670,6241,2555,6768,4127] [5314,1345,7587,1353,7081,5796,3297,4288,611,1387,3256,3655,3842] (by decide)
theorem basis_00110_11:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 11)):=
 E3FixedWidthCompiler.certified _ (by decide) 5519 [2824,7211,11016,11618,14109,7838,5680,12679,2845,7024,7978,2500,4383,3674] [5360,9827,6459,6058,3274,11167,11308,3045,12715,8537,5935,2280,7890,5] (by decide)
theorem basis_00110_12:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 12)):=
 E3FixedWidthCompiler.certified _ (by decide) 4603 [4980,2454,1461,3575,2838,7265,414,6294,951,5906,2075,2648,7555] [7341,7017,1487,536,3301,3342,6463,4841,3473,4859,2198,602,3347] (by decide)
theorem basis_00110_13:E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 13)):=
 E3FixedWidthCompiler.certified _ (by decide) 11793 [4472,11335,6370,12659,7474,5209,15386,10014,10086,16026,10608,11525,3378,6321] [15790,5029,13637,5814,8899,6457,11468,10925,14187,10477,5085,14867,4112,14516] (by decide)
theorem dispatch_00110_0 (g:Nat)(h:g∈([1,2,3,4,5,6,7,8,10,11,12,13]:List Nat)):E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_00110_1
 · exact basis_00110_2
 · exact basis_00110_3
 · exact basis_00110_4
 · exact basis_00110_5
 · exact basis_00110_6
 · exact basis_00110_7
 · exact basis_00110_8
 · exact basis_00110_10
 · exact basis_00110_11
 · exact basis_00110_12
 · exact basis_00110_13
end E3PureBasis
