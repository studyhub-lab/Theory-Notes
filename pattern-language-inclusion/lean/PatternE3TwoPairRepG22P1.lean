import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g22_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 22):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32639,32511,32255,31743,30719,28671,24575,16383,2000,20028,21895] [1,2,4,8,31860,7951,9779,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32639,32511,32255,31743,30719,28671,24575,16383,28585,31057,969] [1,2,4,8,28504,8414,32094,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32639,32511,32255,31743,30719,28671,24575,16383,17821,9951,10470] [1,2,4,8,19177,11040,15458,16,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
