import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g2_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 2):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,128,8063,256,7679,7167,6143,4095,568,1096] [1,2,3931,4408,6540,4,8,32,112,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,128,8063,256,7679,7167,6143,4095,4361,5004] [1,2,6305,3137,4879,4,8,32,112,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,128,8063,256,7679,7167,6143,4095,271,455] [1,2,4203,6184,4012,4,8,32,112,128,256,512,1024] (by decide)
end E3TwoPairFinite
