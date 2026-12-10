import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g3_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 3):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4063,4031,128,3967,3839,3583,3071,2047,283,3828] [1,2,1964,2115,3120,4,8,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4063,4031,128,3967,3839,3583,3071,2047,1926,2069] [1,2,1490,2542,4067,4,8,32,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4063,4031,128,3967,3839,3583,3071,2047,1870,2711] [1,2,3254,2380,1573,4,8,32,64,128,256,512] (by decide)
end E3TwoPairFinite
