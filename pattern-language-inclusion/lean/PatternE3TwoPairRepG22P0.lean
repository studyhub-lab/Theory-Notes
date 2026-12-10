import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g22_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 22):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,3732,4289,21189] [1,2,26688,7727,23433,4,8,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,19207,2818,14452] [1,2,14337,18675,24175,4,8,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,17164,6343,3601] [1,2,30021,15227,6047,4,8,16,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
