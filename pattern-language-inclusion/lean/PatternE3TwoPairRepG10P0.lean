import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g10_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 10):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,8063,7935,7679,7167,6143,4095,3127,3495,6872] [1,2,4263,1656,3120,4,8,16,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,8063,7935,7679,7167,6143,4095,3339,1819,5958] [1,2,2844,7253,3392,4,8,16,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,8127,8063,7935,7679,7167,6143,4095,6349,5399,5762] [1,2,7319,2396,1254,4,8,16,32,64,128,256,512] (by decide)
end E3TwoPairFinite
