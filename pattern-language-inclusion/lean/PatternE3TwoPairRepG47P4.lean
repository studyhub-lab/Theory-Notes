import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g47_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 47):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,45147,28416,39940] [1,2,4,8,16,32,64,128,256,512,1024,12196,20735,35835,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,46042,43985,39741] [1,2,4,8,16,32,64,128,256,512,1024,11301,19502,36034,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,64511,49151,32767,45609,24320,57439] [1,2,4,8,16,32,64,128,256,512,1024,11734,43638,20735,2048,4096] (by decide)
end E3TwoPairFinite
