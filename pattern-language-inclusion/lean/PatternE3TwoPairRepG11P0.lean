import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g11_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 11):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,9684,333,5537] [1,2,14811,2887,6102,4,8,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,10480,5573,9985] [1,2,13912,15547,10749,4,8,16,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16351,16319,16255,16127,15871,15359,14335,12287,8191,16008,4396,9174] [1,2,7668,9093,5595,4,8,16,32,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
