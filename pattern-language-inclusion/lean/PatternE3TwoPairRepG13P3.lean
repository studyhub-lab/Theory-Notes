import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g13_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 13):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,14335,12287,8191,11573,13133,16006] [1,2,4,8,16,32,64,128,8313,2762,4530,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,14335,12287,8191,5674,15118,7301] [1,2,4,8,16,32,64,128,3541,10671,4337,256,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,14335,12287,8191,15089,15123,9618] [1,2,4,8,16,32,64,128,6370,9069,4332,256,512,1024] (by decide)
end E3TwoPairFinite
