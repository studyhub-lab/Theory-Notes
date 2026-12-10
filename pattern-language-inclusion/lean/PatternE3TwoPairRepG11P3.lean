import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g11_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 11):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,14335,12287,8191,7775,8676,3114] [1,2,4,8,16,32,64,128,3232,10869,14702,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,14335,12287,8191,2318,11829,6685] [1,2,4,8,16,32,64,128,4810,14553,13864,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,14335,12287,8191,1116,14848,11825] [1,2,4,8,16,32,64,128,8910,11629,12849,256,512,1024] (by decide)
end E3TwoPairFinite
