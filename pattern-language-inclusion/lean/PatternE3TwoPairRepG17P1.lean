import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g17_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 17):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65279,65023,64511,63487,61439,57343,49151,32767,60020,22306,25418] [1,2,4,8,16,45374,30646,8875,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65279,65023,64511,63487,61439,57343,49151,32767,24281,17823,31351] [1,2,4,8,16,13350,25446,37032,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65279,65023,64511,63487,61439,57343,49151,32767,30874,51774,48322] [1,2,4,8,16,34941,47256,65081,32,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
