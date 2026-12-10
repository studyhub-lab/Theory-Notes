import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g59_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 59):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,63487,61439,57343,49151,32767,1566,62507,45124] [1,2,4,8,16,32,64,128,16353,32309,51311,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,63487,61439,57343,49151,32767,1262,41600,60941] [1,2,4,8,16,32,64,128,33522,48611,51597,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,63487,61439,57343,49151,32767,24279,39869,32942] [1,2,4,8,16,32,64,128,13352,63291,19522,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
