import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g22_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 22):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,28671,24575,16383,11598,17806,17298] [1,2,4,8,16,32,64,128,256,6833,31405,15552,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,28671,24575,16383,3195,16476,14085] [1,2,4,8,16,32,64,128,256,8068,28893,18682,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,28671,24575,16383,19681,16927,22210] [1,2,4,8,16,32,64,128,256,5918,25309,17725,512,1024,2048] (by decide)
end E3TwoPairFinite
