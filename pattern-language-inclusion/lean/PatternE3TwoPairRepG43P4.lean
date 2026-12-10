import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g43_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 43):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,62925,54043,59899] [1,2,4,8,16,32,64,128,256,512,1024,8754,34308,26326,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,61511,60005,20233] [1,2,4,8,16,32,64,128,256,512,1024,10168,17818,54636,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,51326,60253,12677] [1,2,4,8,16,32,64,128,256,512,1024,40570,17570,25379,2048,4096] (by decide)
end E3TwoPairFinite
