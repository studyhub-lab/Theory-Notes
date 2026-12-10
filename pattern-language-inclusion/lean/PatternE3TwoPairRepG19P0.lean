import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g19_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 19):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,10316,6826,6673] [1,2,7774,15072,2807,4,8,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,11001,4012,12902] [1,2,2722,14266,5643,4,8,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,4730,12183,15233] [1,2,3505,4620,16179,4,8,16,32,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
