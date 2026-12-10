import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g13_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 13):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,15871,15359,14335,12287,8191,2727,15215,5520] [1,2,4,8,16,32,9583,4240,11255,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,15871,15359,14335,12287,8191,886,11659,6844] [1,2,4,8,16,32,4724,3977,14071,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,15871,15359,14335,12287,8191,12667,758,1804] [1,2,4,8,16,32,12023,2500,6025,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
