import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g31_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 31):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,15871,15359,14335,12287,8191,4464,14079,8622] [1,2,4,8,16,32,9169,3535,4352,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,15871,15359,14335,12287,8191,1762,675,11072] [1,2,4,8,16,32,6273,8895,3869,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,15871,15359,14335,12287,8191,14571,12381,15920] [1,2,4,8,16,32,12781,6454,2260,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
