import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g22_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 22):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,31390,14136,8667] [1,2,4,8,16,32,64,128,256,512,4449,10439,29570,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,15059,6107,19726] [1,2,4,8,16,32,64,128,256,512,6444,11300,18161,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,22479,20671,16477] [1,2,4,8,16,32,64,128,256,512,13168,5168,24802,1024,2048] (by decide)
end E3TwoPairFinite
