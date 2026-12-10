import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g11_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 11):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,15425,6669,8990] [1,2,4,8,16,32,64,128,256,2494,5618,14099,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,14089,7636,6836] [1,2,4,8,16,32,64,128,256,5163,9547,2294,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,10719,7251,10090] [1,2,4,8,16,32,64,128,256,5548,8076,8853,512,1024] (by decide)
end E3TwoPairFinite
