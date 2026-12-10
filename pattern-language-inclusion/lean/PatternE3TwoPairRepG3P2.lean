import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g3_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 3):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,128,3839,3583,3071,2047,634,2245] [1,2,4,8,16,2522,2597,1861,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,128,3839,3583,3071,2047,3528,2403] [1,2,4,8,16,1175,1896,2460,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,128,3839,3583,3071,2047,3033,3193] [1,2,4,8,16,1286,1785,2246,64,128,256,512] (by decide)
end E3TwoPairFinite
