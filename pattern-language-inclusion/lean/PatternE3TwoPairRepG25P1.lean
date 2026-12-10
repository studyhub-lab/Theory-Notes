import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g25_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 25):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65407,65279,65023,64511,63487,61439,57343,49151,32767,31823,38203,65488] [1,2,4,8,45183,32783,19796,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65407,65279,65023,64511,63487,61439,57343,49151,32767,24814,3995,52017] [1,2,4,8,13281,55450,34462,16,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65407,65279,65023,64511,63487,61439,57343,49151,32767,6176,30742,19564] [1,2,4,8,38515,64117,43660,16,32,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
