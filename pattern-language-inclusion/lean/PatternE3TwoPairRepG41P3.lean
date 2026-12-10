import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g41_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 41):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,61439,57343,49151,32767,64631,18395,17292] [1,2,4,8,16,32,64,128,256,8584,49239,22052,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,61439,57343,49151,32767,46612,22590,11704] [1,2,4,8,16,32,64,128,256,39495,53126,10731,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,61439,57343,49151,32767,35209,31681,4511] [1,2,4,8,16,32,64,128,256,32328,20542,45590,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
