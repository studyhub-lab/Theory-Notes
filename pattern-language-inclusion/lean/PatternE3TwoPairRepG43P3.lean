import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g43_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 43):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,61439,57343,49151,32767,15086,3473,34511] [1,2,4,8,16,32,64,128,256,24174,14609,36656,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,61439,57343,49151,32767,14792,25863,47026] [1,2,4,8,16,32,64,128,256,55989,57986,34893,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,61439,57343,49151,32767,18711,14992,14274] [1,2,4,8,16,32,64,128,256,28551,22895,38973,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
