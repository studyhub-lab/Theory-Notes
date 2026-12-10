import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g5_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 5):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,512,12287,8191,14562,15529] [1,2,4,8,16,32,64,128,256,8534,12363,16308,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,512,12287,8191,6228,6930] [1,2,4,8,16,32,64,128,256,12614,10477,10002,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,512,12287,8191,7271,9445] [1,2,4,8,16,32,64,128,256,6552,13181,15490,1024,2048] (by decide)
end E3TwoPairFinite
