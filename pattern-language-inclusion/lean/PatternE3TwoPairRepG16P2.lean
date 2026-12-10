import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g16_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 16):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,31743,30719,28671,24575,16383,24243,11591,10708] [1,2,4,8,16,32,64,24723,5196,19115,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,31743,30719,28671,24575,16383,4412,7877,5250] [1,2,4,8,16,32,64,31876,11322,24903,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,31743,30719,28671,24575,16383,14611,32136,4208] [1,2,4,8,16,32,64,14491,21859,8311,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
