import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g16_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 16):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,7630,2487,10432] [1,2,30826,11976,7237,4,8,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,25709,19590,376] [1,2,20435,13599,4978,4,8,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,14807,15360,18936] [1,2,18115,6340,30328,4,8,16,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
