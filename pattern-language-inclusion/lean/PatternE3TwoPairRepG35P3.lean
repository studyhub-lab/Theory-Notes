import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g35_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 35):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,61439,57343,49151,32767,38695,35103,35982] [1,2,4,8,16,32,64,128,256,36721,49553,11480,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,61439,57343,49151,32767,45824,14106,37005] [1,2,4,8,16,32,64,128,256,42381,28698,22757,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,61439,57343,49151,32767,32067,6668,29443] [1,2,4,8,16,32,64,128,256,12476,24051,52495,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
