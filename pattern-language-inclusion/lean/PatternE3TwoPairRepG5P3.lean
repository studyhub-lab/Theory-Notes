import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g5_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 5):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,512,14335,12287,8191,9746,10592] [1,2,4,8,16,32,64,128,5869,15757,6418,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,512,14335,12287,8191,7435,5125] [1,2,4,8,16,32,64,128,12814,6388,15857,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,512,14335,12287,8191,7603,9940] [1,2,4,8,16,32,64,128,9771,6220,10708,512,1024,2048] (by decide)
end E3TwoPairFinite
