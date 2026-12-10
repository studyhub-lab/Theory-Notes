import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g7_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 7):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,512,12287,8191,11547,2597] [1,2,4,8,16,32,64,128,256,5348,11738,8741,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,512,12287,8191,9728,11378] [1,2,4,8,16,32,64,128,256,9613,6656,5631,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,512,12287,8191,9826,8422] [1,2,4,8,16,32,64,128,256,10982,6754,5533,1024,2048] (by decide)
end E3TwoPairFinite
