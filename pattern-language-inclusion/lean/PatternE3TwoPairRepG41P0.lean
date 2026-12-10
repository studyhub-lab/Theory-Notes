import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g41_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 41):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,20678,51827,3508] [1,2,55547,40523,43950,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,15148,15411,35895] [1,2,54784,36472,14491,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,45828,61036,33633] [1,2,42509,27564,16947,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
