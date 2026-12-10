import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g56_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 56):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,128,32639,32511,32255,31743,30719,28671,24575,16383,17540,750] [1,2,12560,29070,24385,4,8,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,128,32639,32511,32255,31743,30719,28671,24575,16383,30761,19856] [1,2,29370,15925,21328,4,8,32,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,128,32639,32511,32255,31743,30719,28671,24575,16383,18772,4910] [1,2,26961,11687,23337,4,8,32,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
