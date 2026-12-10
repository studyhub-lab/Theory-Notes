import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g7_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 7):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,512,15871,15359,14335,12287,8191,13588,6704] [1,2,15268,4767,9796,4,8,16,32,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,512,15871,15359,14335,12287,8191,11599,14564] [1,2,11996,13623,5268,4,8,16,32,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,512,15871,15359,14335,12287,8191,9594,5269] [1,2,5777,10926,13120,4,8,16,32,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
