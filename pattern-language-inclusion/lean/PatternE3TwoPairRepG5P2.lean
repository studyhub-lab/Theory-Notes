import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g5_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 5):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,512,15359,14335,12287,8191,1266,4769] [1,2,4,8,16,32,64,9377,11102,13651,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,512,15359,14335,12287,8191,2752,15730] [1,2,4,8,16,32,64,4800,7487,13005,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,512,15359,14335,12287,8191,12783,4937] [1,2,4,8,16,32,64,11062,9417,4880,256,512,1024,2048] (by decide)
end E3TwoPairFinite
