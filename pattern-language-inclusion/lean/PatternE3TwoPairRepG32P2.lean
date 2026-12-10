import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g32_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 32):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,31743,30719,28671,24575,16383,30924,26033,17242] [1,2,4,8,16,32,64,18341,13309,9038,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,31743,30719,28671,24575,16383,26099,31521,19107] [1,2,4,8,16,32,64,8414,18140,4876,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,31743,30719,28671,24575,16383,8018,8318,23809] [1,2,4,8,16,32,64,7213,28671,22611,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
