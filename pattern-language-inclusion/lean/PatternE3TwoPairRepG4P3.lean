import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g4_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 4):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,256,7167,6143,4095,7301,4513] [1,2,4,8,16,32,64,5281,6948,4958,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,256,7167,6143,4095,4754,3901] [1,2,4,8,16,32,64,5186,2925,5053,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,256,7167,6143,4095,2444,7363] [1,2,4,8,16,32,64,2700,7503,3443,256,512,1024] (by decide)
end E3TwoPairFinite
