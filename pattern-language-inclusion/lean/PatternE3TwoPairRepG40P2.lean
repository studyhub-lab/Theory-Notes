import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g40_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 40):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,9799,4493,31407] [1,2,4,8,16,32,11762,30298,28002,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,26229,32521,3993] [1,2,4,8,16,32,20006,28176,32026,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32255,31743,30719,28671,24575,16383,14455,895,32154] [1,2,4,8,16,32,16485,12160,14152,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
