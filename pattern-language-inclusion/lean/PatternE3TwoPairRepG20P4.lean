import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g20_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 20):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,30064,25358,9954] [1,2,4,8,16,32,64,128,256,512,27116,4751,23442,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,16602,31661,3335] [1,2,4,8,16,32,64,128,256,512,8274,31119,20216,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,24575,16383,14009,3075,23081] [1,2,4,8,16,32,64,128,256,512,17878,6470,12284,1024,2048] (by decide)
end E3TwoPairFinite
