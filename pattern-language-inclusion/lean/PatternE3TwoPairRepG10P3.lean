import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g10_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 10):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,7167,6143,4095,2764,4895,5376] [1,2,4,8,16,32,64,2528,1715,6303,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,7167,6143,4095,4127,8041,1438] [1,2,4,8,16,32,64,2070,7831,4961,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,7167,6143,4095,1473,6957,4222] [1,2,4,8,16,32,64,2258,7789,1854,128,256,512] (by decide)
end E3TwoPairFinite
