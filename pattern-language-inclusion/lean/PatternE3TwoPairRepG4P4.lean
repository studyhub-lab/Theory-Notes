import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g4_p4 (m:Fin 3):E3AllLengths.bound (source 4 m 4):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,8063,256,6143,4095,3248,7631] [1,2,4,8,16,32,64,128,7295,4144,6095,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,8063,256,6143,4095,3342,5766] [1,2,4,8,16,32,64,128,4729,3313,2830,512,1024] (by decide)
  · exact E3FixedWidthCompiler.certified _ (by decide) 8191 [8190,8189,8187,8183,8175,8159,8127,8063,256,6143,4095,3472,1153] [1,2,4,8,16,32,64,128,6673,3183,2960,512,1024] (by decide)
end E3TwoPairFinite
