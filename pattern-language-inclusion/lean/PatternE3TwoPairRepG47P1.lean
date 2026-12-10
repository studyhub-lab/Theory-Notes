import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g47_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 47):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65279,65023,64511,63487,61439,57343,49151,32767,18097,33731,44354] [1,2,4,8,16,20380,14126,50625,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65279,65023,64511,63487,61439,57343,49151,32767,35234,36817,28240] [1,2,4,8,16,19982,11997,56353,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65279,65023,64511,63487,61439,57343,49151,32767,50132,35892,2223] [1,2,4,8,16,10123,40688,53403,32,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
