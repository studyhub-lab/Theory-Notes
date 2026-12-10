import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g34_p1 (m:Fin 3):E3AllLengths.bound (source 1 m 34):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32639,32511,32255,31743,30719,28671,24575,16383,28773,23079,24031] [1,2,4,8,4602,17472,13634,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32639,32511,32255,31743,30719,28671,24575,16383,16413,3767,9697] [1,2,4,8,19278,14810,11816,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32639,32511,32255,31743,30719,28671,24575,16383,19921,28063,17133] [1,2,4,8,18338,5710,13326,16,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
