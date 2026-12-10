import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g6_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 6):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,8063,256,7935,7679,7167,6143,4095,2094,1044] [1,2,7353,5855,3545,4,8,16,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,8063,256,7935,7679,7167,6143,4095,3114,3686] [1,2,5102,2918,7991,4,8,16,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,8063,256,7935,7679,7167,6143,4095,7942,4564] [1,2,4002,4999,7066,4,8,16,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
