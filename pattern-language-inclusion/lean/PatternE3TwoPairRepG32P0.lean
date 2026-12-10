import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g32_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 32):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,4837,2447,26521] [1,2,17166,13166,11980,4,8,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,16891,23948,11142] [1,2,6080,28354,9295,4,8,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,15525,32335,6402] [1,2,21687,14430,8244,4,8,16,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
