import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g2_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 2):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,128,8063,256,6143,4095,2718] [1,2,4,8,16,32,64,256,896,5278,7137,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,128,8063,256,6143,4095,1231] [1,2,4,8,16,32,64,256,896,8112,4303,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,128,8063,256,6143,4095,2759] [1,2,4,8,16,32,64,256,896,5319,7096,1024,2048] (by decide)
end E3TwoPairFinite
