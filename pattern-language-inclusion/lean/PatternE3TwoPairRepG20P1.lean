import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g20_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 20):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,31743,30719,28671,24575,16383,13965,11353,23472] [1,2,4,8,16,23997,17551,30683,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,31743,30719,28671,24575,16383,32705,21536,10168] [1,2,4,8,16,4126,19207,28280,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,31743,30719,28671,24575,16383,24788,6266,17330] [1,2,4,8,16,5099,18317,11493,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
