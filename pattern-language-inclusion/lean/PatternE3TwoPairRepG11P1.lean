import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g11_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 11):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16127,15871,15359,14335,12287,8191,6971,13641,6941] [1,2,4,8,16,10246,13780,14672,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16127,15871,15359,14335,12287,8191,4423,12209,12234] [1,2,4,8,16,8725,4622,12237,32,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16127,15871,15359,14335,12287,8191,13434,14519,6862] [1,2,4,8,16,9393,4328,2405,32,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
