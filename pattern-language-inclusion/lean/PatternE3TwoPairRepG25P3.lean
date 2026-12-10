import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g25_p3 (m:Fin 3):E3AllLengths.bound (source 3 m 25):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,57343,49151,32767,46655,12327,654] [1,2,4,8,16,32,64,128,256,512,29208,10688,50857,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,57343,49151,32767,15235,4810,16889] [1,2,4,8,16,32,64,128,256,512,14460,25929,52019,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,65407,65279,65023,57343,49151,32767,30744,5089,35870] [1,2,4,8,16,32,64,128,256,512,13287,28665,36833,1024,2048,4096] (by decide)
end E3TwoPairFinite
