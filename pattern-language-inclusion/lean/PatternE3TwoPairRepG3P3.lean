import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g3_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 3):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,4063,128,3583,3071,2047,425,1813] [1,2,4,8,16,32,1942,3516,1129,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,4063,128,3583,3071,2047,3298,3196] [1,2,4,8,16,32,1890,3102,1181,128,256,512] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,4063,128,3583,3071,2047,3940,1816] [1,2,4,8,16,32,3644,1051,3523,128,256,512] (by decide)
end E3TwoPairFinite
