import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g29_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 29):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,128,15359,14335,12287,8191,5507,2930] [1,2,4,8,16,32,64,11533,5507,6780,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,128,15359,14335,12287,8191,13128,11776] [1,2,4,8,16,32,64,4919,14152,14519,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,128,15359,14335,12287,8191,4695,3728] [1,2,4,8,16,32,64,14151,11375,9104,256,512,1024,2048] (by decide)
end E3TwoPairFinite
