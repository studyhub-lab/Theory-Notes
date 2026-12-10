import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g8_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 8):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,1024,30719,28671,24575,16383,18106,29309] [1,2,4,8,16,32,64,128,11845,12730,27847,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,1024,30719,28671,24575,16383,11747,28767] [1,2,4,8,16,32,64,128,11235,13340,23903,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,1024,30719,28671,24575,16383,17985,4855] [1,2,4,8,16,32,64,128,11966,12609,29878,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
