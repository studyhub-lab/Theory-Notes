import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g43_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 43):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,2292,54636,36474] [1,2,36401,16099,17747,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,17223,45496,51724] [1,2,18891,45355,34495,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,53238,9359,45921] [1,2,62719,9729,23404,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
