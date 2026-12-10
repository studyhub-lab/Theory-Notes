import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g24_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 24):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,27434,26678,28056] [1,2,4,8,16,32,16999,20722,12380,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,3136,16170,23552] [1,2,4,8,16,32,23040,29205,27754,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,282,619,23232] [1,2,4,8,16,32,29902,27435,17599,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
