import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g23_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 23):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,21739,28923,43124] [1,2,4,8,16,32,64,128,256,512,1024,22276,36747,25616,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,36785,44189,62781] [1,2,4,8,16,32,64,128,256,512,1024,33474,19298,25388,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,10093,44625,6688] [1,2,4,8,16,32,64,128,256,512,1024,28988,18862,40415,2048,4096] (by decide)
end E3TwoPairFinite
