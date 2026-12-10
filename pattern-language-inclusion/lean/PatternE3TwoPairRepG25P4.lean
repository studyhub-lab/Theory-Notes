import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g25_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 25):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,59937,8579,7538] [1,2,4,8,16,32,64,128,256,512,1024,31650,9694,39565,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,46890,44803,54318] [1,2,4,8,16,32,64,128,256,512,1024,10453,18684,43780,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,60227,61712,35902] [1,2,4,8,16,32,64,128,256,512,1024,18159,9404,44925,2048,4096] (by decide)
end E3TwoPairFinite
