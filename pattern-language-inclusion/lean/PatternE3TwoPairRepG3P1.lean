import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g3_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 3):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4031,128,3967,3839,3583,3071,2047,3615,3733] [1,2,4,3106,2965,1128,8,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4031,128,3967,3839,3583,3071,2047,3676,1591] [1,2,4,2664,3540,1123,8,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4031,128,3967,3839,3583,3071,2047,1709,2032] [1,2,4,2567,1610,3986,8,32,64,128,256,512] (by decide)
end E3TwoPairFinite
