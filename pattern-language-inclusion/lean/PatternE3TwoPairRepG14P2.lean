import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g14_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 14):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,31743,30719,28671,24575,16383,2206,14092,30286] [1,2,4,8,16,32,64,10611,26690,30371,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,31743,30719,28671,24575,16383,23193,214,13578] [1,2,4,8,16,32,64,29242,5350,15183,128,256,512,1024,2048] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 32767 [32766,32765,32763,32759,32751,32735,32703,31743,30719,28671,24575,16383,24240,6443,11108] [1,2,4,8,16,32,64,19099,5199,26191,128,256,512,1024,2048] (by decide)
end E3TwoPairFinite
