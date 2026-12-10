import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g43_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 43):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,46532,29197,63236] [1,2,4,8,16,32,64,33147,53385,10555,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,52970,45116,48260] [1,2,4,8,16,32,64,49592,9749,44654,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,24944,49903,1894] [1,2,4,8,16,32,64,40729,18320,44182,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
