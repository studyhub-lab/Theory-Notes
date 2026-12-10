import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g38_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 38):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,22755,1637,23970] [1,2,4,8,16,32,17501,15302,5340,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,32026,25801,9586] [1,2,4,8,16,32,23336,19277,9078,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,2395,18173,16143] [1,2,4,8,16,32,22228,7908,9986,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
