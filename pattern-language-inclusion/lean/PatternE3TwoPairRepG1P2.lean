import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g1_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 1):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,64,128,3839,3583,3071,2047,1971] [1,2,4,8,16,3027,3084,3180,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,64,128,3839,3583,3071,2047,1458] [1,2,4,8,16,2770,3341,3437,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,64,128,3839,3583,3071,2047,106] [1,2,4,8,16,2090,4085,3989,128,256,512,1024] (by decide)
end E3TwoPairFinite
