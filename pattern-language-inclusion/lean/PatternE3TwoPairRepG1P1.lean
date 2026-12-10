import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g1_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 1):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,64,128,3967,3839,3583,3071,2047,609] [1,2,4,8,3790,2321,112,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,64,128,3967,3839,3583,3071,2047,736] [1,2,4,8,3727,2384,112,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,64,128,3967,3839,3583,3071,2047,3239] [1,2,4,8,2552,3623,112,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
