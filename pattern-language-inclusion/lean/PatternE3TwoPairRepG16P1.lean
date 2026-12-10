import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g16_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 16):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32639,32511,32255,31743,30719,28671,24575,16383,18542,27183,12317] [1,2,4,8,5873,32179,13377,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32639,32511,32255,31743,30719,28671,24575,16383,9168,28448,29712] [1,2,4,8,30959,7055,23280,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32639,32511,32255,31743,30719,28671,24575,16383,9767,15795,17168] [1,2,4,8,13172,28627,10316,16,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
