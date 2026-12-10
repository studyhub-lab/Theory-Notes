import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g32_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 32):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,22796,13730,25955] [1,2,4,8,16,32,64,128,256,512,5875,10845,26817,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,3606,14524,14258] [1,2,4,8,16,32,64,128,256,512,11075,18509,7657,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,237,6176,29313] [1,2,4,8,16,32,64,128,256,512,12255,28321,24172,1024,2048] (by decide)
end E3TwoPairFinite
