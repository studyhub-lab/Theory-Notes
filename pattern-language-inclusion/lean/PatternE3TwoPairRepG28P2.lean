import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g28_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 28):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,64,7935,7679,7167,6143,4095,2228,6616] [1,2,4,8,16,4487,3531,5752,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,64,7935,7679,7167,6143,4095,191,2430] [1,2,4,8,16,4734,4032,5505,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,64,7935,7679,7167,6143,4095,4503,2002] [1,2,4,8,16,5645,7557,4594,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
