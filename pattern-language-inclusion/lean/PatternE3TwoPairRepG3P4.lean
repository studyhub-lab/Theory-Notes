import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g3_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 3):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,4063,4031,128,3071,2047,1874,1655] [1,2,4,8,16,32,64,1581,3109,4058,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,4063,4031,128,3071,2047,3935,3826] [1,2,4,8,16,32,64,1056,2061,3058,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,4063,4031,128,3071,2047,1776,861] [1,2,4,8,16,32,64,2850,1551,1520,256,512] (by decide)
end E3TwoPairFinite
