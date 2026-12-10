import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g17_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 17):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,57343,49151,32767,23458,36789,38011] [1,2,4,8,16,32,64,128,256,512,13405,36740,19530,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,57343,49151,32767,37021,11532,23007] [1,2,4,8,16,32,64,128,256,512,38432,47426,23283,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,57343,49151,32767,927,12843,1803] [1,2,4,8,16,32,64,128,256,512,41108,63808,26036,1024,2048,4096] (by decide)
end E3TwoPairFinite
