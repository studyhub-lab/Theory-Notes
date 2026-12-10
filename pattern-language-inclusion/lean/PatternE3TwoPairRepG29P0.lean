import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g29_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 29):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,128,16255,16127,15871,15359,14335,12287,8191,14260,3410] [1,2,16046,4619,9082,4,8,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,128,16255,16127,15871,15359,14335,12287,8191,14957,11684] [1,2,11092,13801,4450,4,8,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,128,16255,16127,15871,15359,14335,12287,8191,205,15126] [1,2,12596,8493,8134,4,8,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
