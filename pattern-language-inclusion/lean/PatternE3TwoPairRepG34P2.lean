import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g34_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 34):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,31743,30719,28671,24575,16383,22340,3439,12400] [1,2,4,8,16,32,64,5435,26527,15147,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,31743,30719,28671,24575,16383,8349,1856,24193] [1,2,4,8,16,32,64,12095,17534,24476,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,31743,30719,28671,24575,16383,17238,14723,23175] [1,2,4,8,16,32,64,6057,17656,10492,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
