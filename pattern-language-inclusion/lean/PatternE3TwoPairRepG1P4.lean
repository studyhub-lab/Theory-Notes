import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g1_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 1):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,4063,64,4031,128,3071,2047,3436] [1,2,4,8,16,32,128,448,3692,2515,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,4063,64,4031,128,3071,2047,2322] [1,2,4,8,16,32,128,448,3282,2925,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 4095 [4094,4093,4091,4087,4079,4063,64,4031,128,3071,2047,1569] [1,2,4,8,16,32,128,448,3422,2785,512,1024] (by decide)
end E3TwoPairFinite
