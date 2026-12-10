import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g38_p0 (m:Fin 3):E3AllLengths.bound (source 0 m 38):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,6735,16727,3240] [1,2,21215,10196,7348,4,8,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,16237,3993,13957] [1,2,11790,20796,6162,4,8,16,32,64,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32735,32703,32639,32511,32255,31743,30719,28671,24575,16383,12847,31890,7798] [1,2,27740,19505,6584,4,8,16,32,64,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
