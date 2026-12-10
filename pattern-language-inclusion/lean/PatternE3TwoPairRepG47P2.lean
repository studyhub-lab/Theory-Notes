import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g47_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 47):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65023,64511,63487,61439,57343,49151,32767,16810,3190,26315] [1,2,4,8,16,32,14293,52605,37684,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65023,64511,63487,61439,57343,49151,32767,34223,44864,1791] [1,2,4,8,16,32,12112,19007,40704,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65023,64511,63487,61439,57343,49151,32767,64273,22263,45229] [1,2,4,8,16,32,56538,64628,21768,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
