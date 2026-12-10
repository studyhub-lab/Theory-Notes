import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g10_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 10):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,8063,6143,4095,1750,6957,3548] [1,2,4,8,16,32,64,128,1833,4643,2258,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,8063,6143,4095,5527,3646,2272] [1,2,4,8,16,32,64,128,2753,1384,7606,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,8063,6143,4095,3611,1458,4946] [1,2,4,8,16,32,64,128,1764,2893,4525,256,512] (by decide)
end E3TwoPairFinite
