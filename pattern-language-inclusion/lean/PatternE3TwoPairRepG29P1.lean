import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g29_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 29):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,128,16127,15871,15359,14335,12287,8191,4514,15450] [1,2,4,8,16,5218,7069,13479,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,128,16127,15871,15359,14335,12287,8191,8612,15950] [1,2,4,8,16,6244,6043,14389,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,128,16127,15871,15359,14335,12287,8191,6435,10849] [1,2,4,8,16,13117,15554,9566,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
