import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g43_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 43):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65407,65279,65023,64511,63487,61439,57343,49151,32767,51169,58924,30659] [1,2,4,8,9998,46594,25661,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65407,65279,65023,64511,63487,61439,57343,49151,32767,49885,36757,55264] [1,2,4,8,34063,10146,27048,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65407,65279,65023,64511,63487,61439,57343,49151,32767,29525,40112,12520] [1,2,4,8,39399,12698,19567,16,32,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
