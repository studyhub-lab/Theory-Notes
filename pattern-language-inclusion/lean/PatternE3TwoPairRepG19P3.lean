import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g19_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 19):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,14335,12287,8191,14061,12493,3470] [1,2,4,8,16,32,64,128,2322,9841,15953,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,14335,12287,8191,352,2959,13389] [1,2,4,8,16,32,64,128,14429,6639,5744,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,14335,12287,8191,2129,15910,9566] [1,2,4,8,16,32,64,128,4313,9121,15830,256,512,1024] (by decide)
end E3TwoPairFinite
