import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g2_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 2):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,128,256,7679,7167,6143,4095,4623] [1,2,4,8,16,32,5872,6479,6543,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,128,256,7679,7167,6143,4095,418] [1,2,4,8,16,32,7965,4258,4194,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,128,256,7679,7167,6143,4095,7549] [1,2,4,8,16,32,7869,4354,4546,256,512,1024,2048] (by decide)
end E3TwoPairFinite
