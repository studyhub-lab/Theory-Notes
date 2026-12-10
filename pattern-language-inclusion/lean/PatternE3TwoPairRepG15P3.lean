import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g15_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 15):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,14335,12287,8191,7350,10487,3729] [1,2,4,8,16,32,64,128,9838,10791,7745,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,14335,12287,8191,3390,13359,4319] [1,2,4,8,16,32,64,128,7953,3777,13552,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,14335,12287,8191,8214,5178,8702] [1,2,4,8,16,32,64,128,10472,15661,7724,256,512,1024] (by decide)
end E3TwoPairFinite
