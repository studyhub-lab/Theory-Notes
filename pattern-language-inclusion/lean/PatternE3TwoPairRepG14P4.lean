import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g14_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 14):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,11349,18511,12737] [1,2,4,8,16,32,64,128,256,512,15386,30244,7082,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,30772,14209,25725] [1,2,4,8,16,32,64,128,256,512,5067,10366,27644,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,5069,31528,11458] [1,2,4,8,16,32,64,128,256,512,8407,15589,19261,1024,2048] (by decide)
end E3TwoPairFinite
