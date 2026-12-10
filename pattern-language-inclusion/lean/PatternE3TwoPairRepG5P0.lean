import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g5_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 5):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,512,15871,15359,14335,12287,8191,10029,5476] [1,2,9708,15497,5658,4,8,16,32,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,512,15871,15359,14335,12287,8191,12776,8996] [1,2,10340,7420,15335,4,8,16,32,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,512,15871,15359,14335,12287,8191,14038,6159] [1,2,13542,4645,10684,4,8,16,32,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
