import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g31_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 31):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16255,16127,15871,15359,14335,12287,8191,7355,8512,12626] [1,2,4,8,12802,8669,3172,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16255,16127,15871,15359,14335,12287,8191,12706,8661,15695] [1,2,4,8,13210,5066,14935,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16255,16127,15871,15359,14335,12287,8191,15713,13148,3350] [1,2,4,8,2142,4499,14282,16,32,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
