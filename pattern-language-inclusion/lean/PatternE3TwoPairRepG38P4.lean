import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g38_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 38):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,28687,2210,30819] [1,2,4,8,16,32,64,128,256,512,17308,20588,27841,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,6662,19007,5601] [1,2,4,8,16,32,64,128,256,512,7673,19998,14393,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,17221,14264,29441] [1,2,4,8,16,32,64,128,256,512,26809,10311,21572,1024,2048] (by decide)
end E3TwoPairFinite
