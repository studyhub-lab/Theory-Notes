import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g35_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 35):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,63487,61439,57343,49151,32767,19835,52428,61836] [1,2,4,8,16,32,64,128,28855,13956,47095,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,63487,61439,57343,49151,32767,30291,3504,49951] [1,2,4,8,16,32,64,128,12716,24143,34784,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,63487,61439,57343,49151,32767,50638,22105,47490] [1,2,4,8,16,32,64,128,21926,10033,44876,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
