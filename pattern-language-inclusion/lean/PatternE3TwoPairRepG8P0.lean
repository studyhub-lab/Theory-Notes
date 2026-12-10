import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g8_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 8):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,1024,31743,30719,28671,24575,16383,4344,4846] [1,2,15203,32445,23329,4,8,16,32,64,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,1024,31743,30719,28671,24575,16383,27718,1068] [1,2,14986,31246,24187,4,8,16,32,64,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,1024,31743,30719,28671,24575,16383,7190,29701] [1,2,23681,14461,31235,4,8,16,32,64,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
