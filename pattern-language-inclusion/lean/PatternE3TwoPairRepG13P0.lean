import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g13_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 13):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,1678,11668,3010] [1,2,15335,4687,3885,4,8,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,15983,7429,12035] [1,2,13890,7278,2096,4,8,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,8652,15875,15349] [1,2,15225,8322,3015,4,8,16,32,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
