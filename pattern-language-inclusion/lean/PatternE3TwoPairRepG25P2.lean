import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g25_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 25):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,43537,40794,42479] [1,2,4,8,16,32,64,19493,26315,35600,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,445,31526,28809] [1,2,4,8,16,32,64,20697,44596,16322,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,33396,5597,61185] [1,2,4,8,16,32,64,33406,44533,23842,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
