import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g47_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 47):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,61439,57343,49151,32767,19143,55289,19561] [1,2,4,8,16,32,64,128,256,38806,14136,17414,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,61439,57343,49151,32767,47375,33739,53456] [1,2,4,8,16,32,64,128,256,51995,58347,44511,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,61439,57343,49151,32767,44461,17039,63163] [1,2,4,8,16,32,64,128,256,10834,54836,33092,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
