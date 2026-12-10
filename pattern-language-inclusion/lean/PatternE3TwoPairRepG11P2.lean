import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g11_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 11):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,15871,15359,14335,12287,8191,13609,13738,9469] [1,2,4,8,16,32,4437,6147,9026,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,15871,15359,14335,12287,8191,5393,218,10162] [1,2,4,8,16,32,8973,11875,6117,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,15871,15359,14335,12287,8191,15231,1410,8949] [1,2,4,8,16,32,6013,2176,9098,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
