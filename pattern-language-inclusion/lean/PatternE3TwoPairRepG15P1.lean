import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g15_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 15):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16319,16255,16127,15871,15359,14335,12287,8191,3059,9411,15133] [1,2,4,3716,15738,8346,8,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16319,16255,16127,15871,15359,14335,12287,8191,10331,2391,5064] [1,2,4,7204,12147,2804,8,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16319,16255,16127,15871,15359,14335,12287,8191,14827,5787,12082] [1,2,4,8733,2244,5420,8,16,32,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
