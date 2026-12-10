import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g23_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 23):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65279,65023,64511,63487,61439,57343,49151,32767,54566,11782,38289] [1,2,4,8,16,32608,61998,55159,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65279,65023,64511,63487,61439,57343,49151,32767,556,63561,44132] [1,2,4,8,16,51853,46536,35451,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65279,65023,64511,63487,61439,57343,49151,32767,35705,15778,64002] [1,2,4,8,16,63078,22621,11910,32,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
