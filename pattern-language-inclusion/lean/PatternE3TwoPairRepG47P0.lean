import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g47_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 47):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,55397,20846,12848] [1,2,59544,28963,21969,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,14641,32393,18991] [1,2,50838,65100,38584,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65503,65471,65407,65279,65023,64511,63487,61439,57343,49151,32767,8656,33706,41366] [1,2,45066,35789,65411,4,8,16,32,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
