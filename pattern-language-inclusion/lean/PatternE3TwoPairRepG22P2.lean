import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g22_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 22):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,2201,369,14778] [1,2,4,8,16,32,18629,12238,22051,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,8090,22237,20831] [1,2,4,8,16,32,7205,17888,9506,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,16997,14209,3907] [1,2,4,8,16,32,10558,20028,22950,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
