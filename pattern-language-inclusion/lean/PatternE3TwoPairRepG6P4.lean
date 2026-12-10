import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g6_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 6):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,8063,256,6143,4095,7521,3666] [1,2,4,8,16,32,64,128,5293,2206,3937,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,8063,256,6143,4095,1153,7703] [1,2,4,8,16,32,64,128,4328,7830,6505,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,8063,256,6143,4095,47,1401] [1,2,4,8,16,32,64,128,2351,5766,4473,512,1024] (by decide)
end E3TwoPairFinite
