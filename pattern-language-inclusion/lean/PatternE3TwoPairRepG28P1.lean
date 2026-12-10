import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g28_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 28):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,64,8063,7935,7679,7167,6143,4095,7694,5866] [1,2,4,8,4677,5562,3998,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,64,8063,7935,7679,7167,6143,4095,7904,5907] [1,2,4,8,2127,4016,7580,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,64,8063,7935,7679,7167,6143,4095,688,3412] [1,2,4,8,4948,5291,3919,32,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
