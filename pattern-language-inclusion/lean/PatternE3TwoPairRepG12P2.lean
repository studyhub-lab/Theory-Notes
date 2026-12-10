import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g12_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 12):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,7935,7679,7167,6143,4095,3386,5831,1459] [1,2,4,8,16,2360,4940,5385,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,7935,7679,7167,6143,4095,6349,7035,2109] [1,2,4,8,16,1266,6758,2180,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,7935,7679,7167,6143,4095,4058,7077,1403] [1,2,4,8,16,1541,2202,4932,32,64,128,256,512] (by decide)
end E3TwoPairFinite
