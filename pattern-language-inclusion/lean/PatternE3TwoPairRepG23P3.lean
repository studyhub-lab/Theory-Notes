import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g23_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 23):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,57343,49151,32767,21212,19376,22134] [1,2,4,8,16,32,64,128,256,512,41130,38281,62693,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,57343,49151,32767,11778,17896,12861] [1,2,4,8,16,32,64,128,256,512,63016,28650,14845,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,57343,49151,32767,33214,55661,35741] [1,2,4,8,16,32,64,128,256,512,18066,41507,51952,1024,2048,4096] (by decide)
end E3TwoPairFinite
