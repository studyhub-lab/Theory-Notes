import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g38_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 38):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,30719,28671,24575,16383,9441,7734,23146] [1,2,4,8,16,32,64,128,11465,14295,26716,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,30719,28671,24575,16383,11971,30732,17126] [1,2,4,8,16,32,64,128,6716,26602,23845,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,32639,30719,28671,24575,16383,19644,285,20177] [1,2,4,8,16,32,64,128,17966,20589,32655,256,512,1024,2048] (by decide)
end E3TwoPairFinite
