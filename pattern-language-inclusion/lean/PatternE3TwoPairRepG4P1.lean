import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g4_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 4):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8063,256,7935,7679,7167,6143,4095,6762,1353] [1,2,4,8,2389,8131,4393,16,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8063,256,7935,7679,7167,6143,4095,5733,7244] [1,2,4,8,2650,6793,5996,16,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8063,256,7935,7679,7167,6143,4095,5543,4837] [1,2,4,8,4938,3383,6594,16,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
