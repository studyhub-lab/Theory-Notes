import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g31_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 31):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,15359,14335,12287,8191,692,12037,8614] [1,2,4,8,16,32,64,4730,4043,9177,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,15359,14335,12287,8191,8689,8996,11278] [1,2,4,8,16,32,64,5083,14884,2958,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,15359,14335,12287,8191,11829,5833,8454] [1,2,4,8,16,32,64,8060,5430,15493,128,256,512,1024] (by decide)
end E3TwoPairFinite
