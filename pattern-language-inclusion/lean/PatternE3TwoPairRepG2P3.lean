import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g2_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 2):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,128,256,7167,6143,4095,671] [1,2,4,8,16,32,64,8160,7776,4255,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,128,256,7167,6143,4095,653] [1,2,4,8,16,32,64,8178,7794,4237,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,128,256,7167,6143,4095,4936] [1,2,4,8,16,32,64,5687,6071,6472,512,1024,2048] (by decide)
end E3TwoPairFinite
