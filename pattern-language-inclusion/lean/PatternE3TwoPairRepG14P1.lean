import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g14_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 14):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,31743,30719,28671,24575,16383,19814,27520,14430] [1,2,4,8,16,24248,31783,5721,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,31743,30719,28671,24575,16383,16337,801,26536] [1,2,4,8,16,6158,17175,27785,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,31743,30719,28671,24575,16383,31095,17854,3678] [1,2,4,8,16,24297,10049,4296,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
