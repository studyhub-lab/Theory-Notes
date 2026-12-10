import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g29_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 29):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,128,15871,15359,14335,12287,8191,370,4512] [1,2,4,8,16,32,11167,8077,9312,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,128,15871,15359,14335,12287,8191,12641,11901] [1,2,4,8,16,32,14435,5022,14236,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,128,15871,15359,14335,12287,8191,910,3694] [1,2,4,8,16,32,7985,15583,4302,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
