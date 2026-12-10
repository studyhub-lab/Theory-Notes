import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g6_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 6):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,256,7679,7167,6143,4095,3404,1235] [1,2,4,8,16,32,2892,3251,5804,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,256,7679,7167,6143,4095,3776,6994] [1,2,4,8,16,32,5842,4397,3135,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,256,7679,7167,6143,4095,4254,1251] [1,2,4,8,16,32,7485,6850,5788,128,256,512,1024] (by decide)
end E3TwoPairFinite
