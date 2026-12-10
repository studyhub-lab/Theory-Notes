import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g8_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 8):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,1024,28671,24575,16383,11038,5663] [1,2,4,8,16,32,64,128,256,17951,13537,23008,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,1024,28671,24575,16383,29311,23061] [1,2,4,8,16,32,64,128,256,30613,18922,26730,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,1024,28671,24575,16383,22328,22929] [1,2,4,8,16,32,64,128,256,14136,32598,10439,1024,2048,4096] (by decide)
end E3TwoPairFinite
