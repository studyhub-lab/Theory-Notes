import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g32_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 32):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,30719,28671,24575,16383,25285,15519,3678] [1,2,4,8,16,32,64,128,20129,26305,23963,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,30719,28671,24575,16383,32394,26653,11341] [1,2,4,8,16,32,64,128,4213,23239,26704,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,30719,28671,24575,16383,13282,3188,9870] [1,2,4,8,16,32,64,128,19313,26106,6429,256,512,1024,2048] (by decide)
end E3TwoPairFinite
