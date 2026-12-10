import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g10_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 10):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8063,7935,7679,7167,6143,4095,5354,7183,1476] [1,2,4,8,1381,5678,6971,16,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8063,7935,7679,7167,6143,4095,1328,850,6979] [1,2,4,8,6913,2973,1887,16,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8063,7935,7679,7167,6143,4095,7383,6461,1382] [1,2,4,8,4953,1128,2258,16,32,64,128,256,512] (by decide)
end E3TwoPairFinite
