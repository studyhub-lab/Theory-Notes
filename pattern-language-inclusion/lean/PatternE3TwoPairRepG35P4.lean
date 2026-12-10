import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g35_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 35):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,46475,59935,38378] [1,2,4,8,16,32,64,128,256,512,1024,10868,17888,41057,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,13059,24370,32830] [1,2,4,8,16,32,64,128,256,512,1024,15612,58352,20685,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,28794,43931,7779] [1,2,4,8,16,32,64,128,256,512,1024,14213,19556,39324,2048,4096] (by decide)
end E3TwoPairFinite
