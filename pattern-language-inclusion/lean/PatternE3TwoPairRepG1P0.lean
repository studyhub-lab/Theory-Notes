import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g1_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 1):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4063,64,4031,128,3839,3583,3071,2047,468,2703] [1,2,3364,1927,2388,4,16,56,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4063,64,4031,128,3839,3583,3071,2047,77,2310] [1,2,2650,3667,2046,4,16,56,64,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4063,64,4031,128,3839,3583,3071,2047,2348,3620] [1,2,2972,3520,1451,4,16,56,64,128,256,512] (by decide)
end E3TwoPairFinite
