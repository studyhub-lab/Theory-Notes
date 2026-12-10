import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g13_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 13):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,11497,14908,504] [1,2,4,8,16,32,64,128,256,2838,4547,15570,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,7534,9728,3034] [1,2,4,8,16,32,64,128,256,3217,9765,5119,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,125,7513,11225] [1,2,4,8,16,32,64,128,256,5286,8742,14594,512,1024] (by decide)
end E3TwoPairFinite
