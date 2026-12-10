import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g15_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 15):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,15871,15359,14335,12287,8191,6197,6519,5828] [1,2,4,8,16,32,15673,5320,9531,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,15871,15359,14335,12287,8191,891,3784,15872] [1,2,4,8,16,32,14732,3972,5687,64,128,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,15871,15359,14335,12287,8191,4671,9281,7379] [1,2,4,8,16,32,7934,14098,9324,64,128,256,512,1024] (by decide)
end E3TwoPairFinite
