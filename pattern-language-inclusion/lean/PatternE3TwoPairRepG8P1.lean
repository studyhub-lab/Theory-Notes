import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g8_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 8):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,1024,31743,30719,28671,24575,16383,11358,4051] [1,2,4,8,16,23564,10910,26733,32,64,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,1024,31743,30719,28671,24575,16383,31564,27847] [1,2,4,8,16,17528,16364,25963,32,64,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,1024,31743,30719,28671,24575,16383,21090,16838] [1,2,4,8,16,20313,31387,11069,32,64,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
