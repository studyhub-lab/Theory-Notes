import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g34_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 34):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,9167,14027,6553] [1,2,4,8,16,32,64,128,256,512,20070,10548,32610,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,14904,13267,1805] [1,2,4,8,16,32,64,128,256,512,6599,12779,32025,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,31208,6092,8477] [1,2,4,8,16,32,64,128,256,512,4631,11315,29894,1024,2048] (by decide)
end E3TwoPairFinite
