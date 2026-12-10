import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g41_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 41):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,59882,25968,33292] [1,2,4,8,16,32,64,128,256,512,1024,29850,9749,57212,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,12579,32993,59641] [1,2,4,8,16,32,64,128,256,512,1024,16092,34566,63172,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,62798,25015,35969] [1,2,4,8,16,32,64,128,256,512,1024,8881,29945,65415,2048,4096] (by decide)
end E3TwoPairFinite
