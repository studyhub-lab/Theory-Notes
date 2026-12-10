import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g38_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 38):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,31743,30719,28671,24575,16383,3903,2992,1951] [1,2,4,8,16,24975,11919,12431,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,31743,30719,28671,24575,16383,16575,7198,14272] [1,2,4,8,16,18719,6112,29342,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,31743,30719,28671,24575,16383,14756,9325,7258] [1,2,4,8,16,26391,6363,11122,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
