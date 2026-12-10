import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g23_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 23):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,4628,21371,23019] [1,2,4,8,16,32,64,21892,26735,38036,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,58878,65374,15378] [1,2,4,8,16,32,64,16417,64333,8961,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,32981,2552,41786] [1,2,4,8,16,32,64,35781,28973,24199,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
