import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g12_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 12):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8127,8063,7935,7679,7167,6143,4095,5935,1761,6935] [1,2,4,3646,1304,7846,8,16,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8127,8063,7935,7679,7167,6143,4095,4150,7057,7662] [1,2,4,1529,4161,3447,8,16,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8127,8063,7935,7679,7167,6143,4095,7390,6261,8162] [1,2,4,2290,6391,1121,8,16,32,64,128,256,512] (by decide)
end E3TwoPairFinite
