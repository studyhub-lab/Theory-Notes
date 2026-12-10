import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g20_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 20):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,5736,17091,29728] [1,2,4,8,16,32,23624,15019,10172,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,15387,18132,8796] [1,2,4,8,16,32,21447,27784,10027,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,30097,21349,4275] [1,2,4,8,16,32,4462,9626,23714,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
