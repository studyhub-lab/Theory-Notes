import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g6_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 6):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8127,8063,256,7935,7679,7167,6143,4095,369,5209] [1,2,4,3990,6911,4822,8,16,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8127,8063,256,7935,7679,7167,6143,4095,4150,414] [1,2,4,3033,7151,6025,8,16,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8127,8063,256,7935,7679,7167,6143,4095,4371,6476] [1,2,4,5676,3107,7600,8,16,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
