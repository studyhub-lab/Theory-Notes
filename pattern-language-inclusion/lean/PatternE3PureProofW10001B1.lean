import PatternE3WidthCertificate
import PatternE3PureOrbitNormalization
namespace E3PureBasis
open PatlangInclusionDepth E3PureRuns E3PureOrbit
set_option maxRecDepth 60000
set_option maxHeartbeats 80000000
theorem basis_10001_14:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 14)):=
 E3FixedWidthCompiler.certified _ (by decide) 16619 [17349,31145,9741,2924,29158,9087,5743,9647,9342,7714,9535,1165,9141,15407,18649] [10881,594,23821,31591,8815,8556,20474,9967,24699,25902,12020,16721,10053,19397,5949] (by decide)
theorem basis_10001_15:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 15)):=
 E3FixedWidthCompiler.certified _ (by decide) 3043 [9126,3312,13790,15787,12054,9630,15010,11838,332,11508,11025,16132,2366,157] [13803,13656,4543,13982,908,4156,16096,4021,9778,12307,5404,2312,16068,5053] (by decide)
theorem basis_10001_16:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 16)):=
 E3FixedWidthCompiler.certified _ (by decide) 31194 [18544,19628,3070,23619,31992,2964,30076,568,23664,9071,2163,30777,31862,29308,14175] [9752,25617,28154,9579,26266,9627,25797,15504,14279,25050,30301,26365,30556,6379,17928] (by decide)
theorem basis_10001_17:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 17)):=
 E3FixedWidthCompiler.certified _ (by decide) 22641 [10989,6933,47214,29953,35100,18245,25264,53479,50157,15236,26151,42741,24333,22789,37042,19502] [31974,54454,59630,45629,49690,24411,38607,26268,50016,25157,57464,62204,50734,55906,32861,27298] (by decide)
theorem basis_10001_19:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 19)):=
 E3FixedWidthCompiler.certified _ (by decide) 1571 [4433,14679,14436,3939,8557,10029,14979,14558,15619,7595,7592,6037,14848,15195] [473,2009,7793,11262,2766,12333,11221,5696,15589,5517,15976,5944,494,3731] (by decide)
theorem basis_10001_20:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 20)):=
 E3FixedWidthCompiler.certified _ (by decide) 11914 [18508,5424,30947,11432,26436,29172,5026,21688,4798,22424,5969,23845,20944,20645,27827] [31219,24875,12445,21578,1588,43,7378,15813,25507,24840,15248,19958,24946,8342,2734] (by decide)
theorem basis_10001_22:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 22)):=
 E3FixedWidthCompiler.certified _ (by decide) 7969 [12410,17228,25573,22640,30899,13761,23448,17439,27846,8630,7010,2955,31823,28266,8314] [12873,816,5389,7726,31362,10670,13486,32102,235,32491,471,26116,16385,30889,954] (by decide)
theorem basis_10001_23:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 23)):=
 E3FixedWidthCompiler.certified _ (by decide) 20029 [10100,62003,47362,56435,35724,38508,49790,16511,35806,44816,51916,32560,41450,56957,18280,34287] [4699,55150,25648,40288,25319,37579,46233,32716,48347,3638,12687,23758,34868,55268,3154,7341] (by decide)
theorem basis_10001_24:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 24)):=
 E3FixedWidthCompiler.certified _ (by decide) 1397 [7712,30092,5086,21996,8524,6632,10988,9612,24208,9147,26942,7728,30625,15090,26508] [17766,16963,20745,11626,2049,32612,5565,24711,31672,22115,30122,12904,5729,27347,5859] (by decide)
theorem basis_10001_25:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 25)):=
 E3FixedWidthCompiler.certified _ (by decide) 56389 [42109,8985,50148,40101,49503,42545,46610,7045,33727,4566,37089,57760,2021,23650,61309,63106] [48128,54109,31669,434,25655,40769,31550,38037,16951,280,30543,29644,61564,2455,28898,43945] (by decide)
theorem basis_10001_26:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 26)):=
 E3FixedWidthCompiler.certified _ (by decide) 67550 [36748,122186,116468,39158,56211,63733,429,26832,12403,82405,59522,124737,92864,87940,44956,8069,104861] [93759,55114,22972,26426,13282,48679,60257,3589,118692,92103,130291,81956,98893,29667,117438,2889,83109] (by decide)
theorem basis_10001_28:E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 28)):=
 E3FixedWidthCompiler.certified _ (by decide) 64 [8127,5530,7323,6251,1217,6465,2467,2110,7591,4311,1959,6856,5785] [1431,5410,636,2973,5746,718,4407,1693,7257,7406,794,6600,38] (by decide)
theorem dispatch_10001_1 (g:Nat)(h:g∈([14,15,16,17,19,20,22,23,24,25,26,28]:List Nat)):E3AllLengths.bound (saturated 2 [1,0,0,0,1] (digits 4 g)):=by
 simp only [List.mem_cons,List.not_mem_nil,or_false] at h
 rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact basis_10001_14
 · exact basis_10001_15
 · exact basis_10001_16
 · exact basis_10001_17
 · exact basis_10001_19
 · exact basis_10001_20
 · exact basis_10001_22
 · exact basis_10001_23
 · exact basis_10001_24
 · exact basis_10001_25
 · exact basis_10001_26
 · exact basis_10001_28
end E3PureBasis
