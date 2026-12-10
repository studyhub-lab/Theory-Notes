import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g13_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 13):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16255,16127,15871,15359,14335,12287,8191,9370,8171,2486] [1,2,4,8,5124,11692,9929,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16255,16127,15871,15359,14335,12287,8191,10025,7194,14134] [1,2,4,8,10767,13676,8473,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16255,16127,15871,15359,14335,12287,8191,4498,15416,11817] [1,2,4,8,12865,7610,4215,16,32,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
