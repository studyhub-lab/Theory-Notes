import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g31_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 31):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,7329,9496,14534] [1,2,4,8,16,32,64,128,256,3422,11367,8121,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,6256,7038,9464] [1,2,4,8,16,32,64,128,256,6414,5249,14857,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 16383 [16382,16381,16379,16375,16367,16351,16319,16255,16127,12287,8191,10831,2513,5749] [1,2,4,8,16,32,64,128,256,7582,2992,9610,512,1024] (by decide)
end E3TwoPairFinite
