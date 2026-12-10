import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g17_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 17):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,63487,61439,57343,49151,32767,58198,51485,28282] [1,2,4,8,16,32,64,128,37509,25931,9129,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,63487,61439,57343,49151,32767,19958,22068,2988] [1,2,4,8,16,32,64,128,21963,13833,40531,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,63487,61439,57343,49151,32767,31281,56960,50423] [1,2,4,8,16,32,64,128,17535,50039,29873,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
