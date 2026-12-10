import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g14_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 14):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,28671,24575,16383,7450,18260,26656] [1,2,4,8,16,32,64,128,256,7397,24378,9899,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,28671,24575,16383,5904,17391,22665] [1,2,4,8,16,32,64,128,256,32649,15103,7407,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,28671,24575,16383,19872,30178,18801] [1,2,4,8,16,32,64,128,256,5727,20689,13890,512,1024,2048] (by decide)
end E3TwoPairFinite
