import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g2_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 2):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,128,256,7935,7679,7167,6143,4095,3805] [1,2,4,8,16,6274,5949,224,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,128,256,7935,7679,7167,6143,4095,3117] [1,2,4,8,16,5837,6514,224,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,128,256,7935,7679,7167,6143,4095,604] [1,2,4,8,16,7779,4572,224,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
