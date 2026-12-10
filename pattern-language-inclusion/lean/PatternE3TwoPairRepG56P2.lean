import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g56_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 56):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,128,32255,31743,30719,28671,24575,16383,6257,5488] [1,2,4,8,16,32,31998,23183,25345,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,128,32255,31743,30719,28671,24575,16383,29773,17748] [1,2,4,8,16,32,29670,20139,27673,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,128,32255,31743,30719,28671,24575,16383,11147,17021] [1,2,4,8,16,32,13620,26057,10955,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
