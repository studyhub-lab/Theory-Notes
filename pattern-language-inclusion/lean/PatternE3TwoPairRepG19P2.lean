import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g19_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 19):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16127,15871,15359,14335,12287,8191,1377,13233,9356] [1,2,4,8,16,13053,4494,3934,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16127,15871,15359,14335,12287,8191,9859,10080,3785] [1,2,4,8,16,9782,11530,4895,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16127,15871,15359,14335,12287,8191,6271,15506,10529] [1,2,4,8,16,15955,11838,3296,32,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
