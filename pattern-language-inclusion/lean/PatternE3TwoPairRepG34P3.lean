import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g34_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 34):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,30719,28671,24575,16383,22683,26318,32049] [1,2,4,8,16,32,64,128,9009,16590,30619,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,30719,28671,24575,16383,9922,8864,9727] [1,2,4,8,16,32,64,128,6973,19200,12386,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,30719,28671,24575,16383,23428,32091,10846] [1,2,4,8,16,32,64,128,24282,8356,5243,256,512,1024,2048] (by decide)
end E3TwoPairFinite
