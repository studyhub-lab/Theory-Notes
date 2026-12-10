import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g20_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 20):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,28671,24575,16383,6236,25443,7317] [1,2,4,8,16,32,64,128,256,19818,20681,29269,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,28671,24575,16383,13103,25075,27423] [1,2,4,8,16,32,64,128,256,15068,17120,23088,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,28671,24575,16383,31932,14507,5840] [1,2,4,8,16,32,64,128,256,4419,14359,19759,512,1024,2048] (by decide)
end E3TwoPairFinite
