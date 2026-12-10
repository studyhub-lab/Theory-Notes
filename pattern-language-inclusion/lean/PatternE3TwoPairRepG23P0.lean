import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g23_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 23):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,38071,22320,10123] [1,2,30835,11624,58239,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,64771,9301,53764] [1,2,42467,23414,57033,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,15764,33746,27149] [1,2,30666,14415,37566,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
