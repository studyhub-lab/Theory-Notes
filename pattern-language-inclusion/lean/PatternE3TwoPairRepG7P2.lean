import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g7_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 7):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,512,15359,14335,12287,8191,6884,14809] [1,2,4,8,16,32,64,5860,6427,8486,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,512,15359,14335,12287,8191,4905,6188] [1,2,4,8,16,32,64,6998,5289,9900,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,512,15359,14335,12287,8191,9871,2306] [1,2,4,8,16,32,64,6543,5744,13554,256,512,1024,2048] (by decide)
end E3TwoPairFinite
