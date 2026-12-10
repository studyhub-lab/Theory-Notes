import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g10_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 10):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,7935,7679,7167,6143,4095,887,6796,3790] [1,2,4,8,16,4657,6786,1928,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,7935,7679,7167,6143,4095,3262,1039,2426] [1,2,4,8,16,8148,1633,4805,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,7935,7679,7167,6143,4095,7109,7968,6035] [1,2,4,8,16,1178,5526,7561,32,64,128,256,512] (by decide)
end E3TwoPairFinite
