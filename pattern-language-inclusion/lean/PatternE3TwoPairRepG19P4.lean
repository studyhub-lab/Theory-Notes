import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g19_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 19):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,3057,5789,6391] [1,2,4,8,16,32,64,128,256,11014,3598,5474,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,7488,753,1038] [1,2,4,8,16,32,64,128,256,3263,15424,11086,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,2222,8671,11354] [1,2,4,8,16,32,64,128,256,9125,11508,7537,512,1024] (by decide)
end E3TwoPairFinite
