import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g28_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 28):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,64,8127,8063,7935,7679,7167,6143,4095,1646,6836] [1,2,6365,4435,3681,4,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,64,8127,8063,7935,7679,7167,6143,4095,4549,4340] [1,2,3177,5059,6213,4,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8159,64,8127,8063,7935,7679,7167,6143,4095,5803,1156] [1,2,4408,3519,7016,4,16,32,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
