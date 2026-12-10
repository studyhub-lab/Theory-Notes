import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g6_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 6):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,256,7167,6143,4095,1897,3312] [1,2,4,8,16,32,64,3606,7654,2537,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,256,7167,6143,4095,221,7987] [1,2,4,8,16,32,64,4172,6289,6067,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,256,7167,6143,4095,4754,6998] [1,2,4,8,16,32,64,4393,2925,5846,256,512,1024] (by decide)
end E3TwoPairFinite
