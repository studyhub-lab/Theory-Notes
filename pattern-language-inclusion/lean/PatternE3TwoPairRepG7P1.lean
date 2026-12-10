import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g7_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 7):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16255,16127,512,15871,15359,14335,12287,8191,10145,11724] [1,2,4,8,15858,6513,11260,16,32,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16255,16127,512,15871,15359,14335,12287,8191,10285,12136] [1,2,4,8,9239,6861,12709,16,32,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16255,16127,512,15871,15359,14335,12287,8191,2718,11191] [1,2,4,8,4702,14377,9480,16,32,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
