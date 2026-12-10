import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g15_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 15):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,9315,455,15468] [1,2,7348,14263,8307,4,8,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,12588,15415,8440] [1,2,9187,4216,2523,4,8,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,8141,4905,7776] [1,2,6556,12713,3078,4,8,16,32,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
