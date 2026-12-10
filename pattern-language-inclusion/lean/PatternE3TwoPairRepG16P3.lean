import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g16_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 16):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,28671,24575,16383,2608,31758,18375] [1,2,4,8,16,32,64,128,256,8689,8143,17976,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,28671,24575,16383,23101,3535,24679] [1,2,4,8,16,32,64,128,256,11824,5570,30826,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,28671,24575,16383,8926,17471,23698] [1,2,4,8,16,32,64,128,256,17773,31116,25261,512,1024,2048] (by decide)
end E3TwoPairFinite
