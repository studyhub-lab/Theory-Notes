import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g59_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 59):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,50590,33376,14564] [1,2,4,8,16,32,64,61541,49146,10081,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,62288,8835,12767] [1,2,4,8,16,32,64,8623,23548,39328,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,35391,47767,37311] [1,2,4,8,16,32,64,26152,18664,36288,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
