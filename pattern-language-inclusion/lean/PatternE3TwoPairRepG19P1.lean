import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g19_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 19):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16255,16127,15871,15359,14335,12287,8191,1051,11938,10834] [1,2,4,8,16356,8893,11721,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16255,16127,15871,15359,14335,12287,8191,7979,2910,3129] [1,2,4,8,10850,5777,9846,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16255,16127,15871,15359,14335,12287,8191,541,15922,973] [1,2,4,8,14349,8079,4157,16,32,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
