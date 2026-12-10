import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g12_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 12):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,8063,7935,7679,7167,6143,4095,1230,1499,5344] [1,2,2884,7490,1893,4,8,16,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,8063,7935,7679,7167,6143,4095,2775,7338,499] [1,2,5476,1700,7437,4,8,16,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,8063,7935,7679,7167,6143,4095,2597,4725,219] [1,2,5092,2482,3848,4,8,16,32,64,128,256,512] (by decide)
end E3TwoPairFinite
