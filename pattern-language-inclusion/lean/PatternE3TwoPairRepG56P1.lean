import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g56_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 56):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,128,32511,32255,31743,30719,28671,24575,16383,10096,11585] [1,2,4,8,16,25233,32110,13839,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,128,32511,32255,31743,30719,28671,24575,16383,3261,23585] [1,2,4,8,16,9021,15554,29724,64,128,256,512,1024,2048,4096] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,128,32511,32255,31743,30719,28671,24575,16383,12871,31101] [1,2,4,8,16,29402,27941,16770,64,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
