import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g17_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 17):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,4209,53659,28109] [1,2,17868,30782,37446,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,428,59974,3066] [1,2,40577,32126,16331,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,53644,61849,64820] [1,2,16846,32859,9679,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
