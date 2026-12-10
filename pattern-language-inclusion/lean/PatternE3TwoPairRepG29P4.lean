import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g29_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 29):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,128,16255,16127,12287,8191,7579,15071] [1,2,4,8,16,32,64,256,512,6244,8736,13499,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,128,16255,16127,12287,8191,14936,9775] [1,2,4,8,16,32,64,256,512,14984,4903,10064,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,128,16255,16127,12287,8191,11673,9346] [1,2,4,8,16,32,64,256,512,5222,10370,12827,1024,2048] (by decide)
end E3TwoPairFinite
