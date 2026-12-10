import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
namespace E3TwoPairFinite
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000
theorem fixed_0_80 (m:Fin 3):E3AllLengths.bound (source 0 m 80):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 524287 [524286,524285,524255,524223,524159,524031,523775,523263,522239,520191,516095,507903,491519,458751,393215,262143,3856,277485,24344] [1,2,324639,330240,161922,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 524287 [524286,524285,524255,524223,524159,524031,523775,523263,522239,520191,516095,507903,491519,458751,393215,262143,467187,212747,258767] [1,2,399800,459352,295332,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768] (by decide)
  · exact E3TwoPairsExamples.original2
end E3TwoPairFinite
