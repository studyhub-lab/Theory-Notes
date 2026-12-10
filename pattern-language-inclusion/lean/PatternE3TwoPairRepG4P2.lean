import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g4_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 4):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,256,7679,7167,6143,4095,4666,600] [1,2,4,8,16,32,7202,7133,3322,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,256,7679,7167,6143,4095,4672,2808] [1,2,4,8,16,32,6599,7736,5383,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,256,7679,7167,6143,4095,3471,6335] [1,2,4,8,16,32,3248,2895,7472,128,256,512,1024] (by decide)
end E3TwoPairFinite
