import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g41_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 41):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65279,65023,64511,63487,61439,57343,49151,32767,20150,24370,12374] [1,2,4,8,16,64461,13865,25124,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65279,65023,64511,63487,61439,57343,49151,32767,36797,62556,54901] [1,2,4,8,16,50249,11778,34090,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65279,65023,64511,63487,61439,57343,49151,32767,25776,39268,65475] [1,2,4,8,16,32796,13167,19675,32,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
