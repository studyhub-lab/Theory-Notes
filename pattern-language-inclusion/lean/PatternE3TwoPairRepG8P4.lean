import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g8_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 8):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,1024,24575,16383,2995,21563] [1,2,4,8,16,32,64,128,256,512,27767,19396,21563,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,1024,24575,16383,13605,12647] [1,2,4,8,16,32,64,128,256,512,24642,13018,11557,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,32511,32255,1024,24575,16383,15331,19553] [1,2,4,8,16,32,64,128,256,512,12316,21601,19358,2048,4096] (by decide)
end E3TwoPairFinite
