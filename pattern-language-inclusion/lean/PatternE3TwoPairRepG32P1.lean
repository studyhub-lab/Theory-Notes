import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g32_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 32):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,31743,30719,28671,24575,16383,7022,26586,1715] [1,2,4,8,16,8965,20268,7313,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,31743,30719,28671,24575,16383,20087,26685,8397] [1,2,4,8,16,19442,13514,5672,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32511,32255,31743,30719,28671,24575,16383,10524,8646,10921] [1,2,4,8,16,11225,19126,31660,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
