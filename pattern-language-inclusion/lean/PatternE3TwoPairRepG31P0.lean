import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g31_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 31):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,9004,14137,13252] [1,2,4378,10780,2971,4,8,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,2228,11854,8680] [1,2,12790,3819,4661,4,8,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,4302,12596,10600] [1,2,12086,4571,3557,4,8,16,32,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
