import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g7_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 7):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,512,14335,12287,8191,2483,9055] [1,2,4,8,16,32,64,128,10591,15084,9888,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,512,14335,12287,8191,2881,7563] [1,2,4,8,16,32,64,128,4929,10356,7358,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,512,14335,12287,8191,12014,13361] [1,2,4,8,16,32,64,128,5137,14047,7150,512,1024,2048] (by decide)
end E3TwoPairFinite
