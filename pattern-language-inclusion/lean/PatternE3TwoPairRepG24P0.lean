import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g24_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 24):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,22468,6715,116] [1,2,11448,20467,23284,4,8,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,17395,3022,4569] [1,2,19910,23110,11909,4,8,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,16791,24970,5068] [1,2,28234,6092,19847,4,8,16,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
