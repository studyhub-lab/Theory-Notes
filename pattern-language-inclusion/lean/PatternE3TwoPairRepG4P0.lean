import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g4_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 4):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,8063,256,7935,7679,7167,6143,4095,2638,7528] [1,2,7622,5932,3413,4,8,16,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,8063,256,7935,7679,7167,6143,4095,7207,6413] [1,2,3943,6470,4510,4,8,16,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,8063,256,7935,7679,7167,6143,4095,7528,762] [1,2,5953,3884,8146,4,8,16,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
