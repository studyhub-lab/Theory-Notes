import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g40_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 40):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32639,32511,32255,31743,30719,28671,24575,16383,12210,26588,30819] [1,2,4,8,16636,8963,6669,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32639,32511,32255,31743,30719,28671,24575,16383,4029,28903,8286] [1,2,4,8,8680,19441,7682,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32639,32511,32255,31743,30719,28671,24575,16383,11953,27420,8527] [1,2,4,8,29549,14525,6702,16,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
