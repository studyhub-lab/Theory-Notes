import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g59_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 59):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,25248,62790,17685] [1,2,4,8,16,32,64,128,256,512,1024,17081,30694,42933,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,57729,10477,22401] [1,2,4,8,16,32,64,128,256,512,1024,31084,24338,59666,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,39372,13173,52771] [1,2,4,8,16,32,64,128,256,512,1024,23690,45039,11827,2048,4096] (by decide)
end E3TwoPairFinite
