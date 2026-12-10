import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g5_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 5):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16127,512,15871,15359,14335,12287,8191,1453,13675] [1,2,4,8,16,13177,7826,8852,32,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16127,512,15871,15359,14335,12287,8191,14787,4984] [1,2,4,8,16,4508,13796,11015,32,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16127,512,15871,15359,14335,12287,8191,6764,12839] [1,2,4,8,16,11335,14859,6451,32,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
