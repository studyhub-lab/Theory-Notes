import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g24_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 24):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32703,32639,32511,32255,31743,30719,28671,24575,16383,499,19870,3404] [1,2,4,8132,26650,9801,8,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32703,32639,32511,32255,31743,30719,28671,24575,16383,13007,16475,21] [1,2,4,26638,15956,10228,8,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32703,32639,32511,32255,31743,30719,28671,24575,16383,1326,8631,21902] [1,2,4,11208,8025,23056,8,16,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
