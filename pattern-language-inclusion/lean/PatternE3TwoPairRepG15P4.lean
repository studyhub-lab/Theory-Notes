import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g15_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 15):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,14872,6281,468] [1,2,4,8,16,32,64,128,256,7313,2535,13149,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,8217,11504,15149] [1,2,4,8,16,32,64,128,256,4879,8402,14395,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,15476,2819,1297] [1,2,4,8,16,32,64,128,256,2443,5884,12133,512,1024] (by decide)
end E3TwoPairFinite
