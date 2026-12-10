import PatternE3TwoPairFinite
import PatternE3TwoPairsExamples
import PatternE3CanonicalTransport
namespace E3TwoPairFinite
set_option maxRecDepth 60000
set_option maxHeartbeats 18000000
theorem rep_g41_p2 (m:Fin 3):E3AllLengths.bound (source 2 m 41):=by
  fin_cases m
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,23267,33566,12718] [1,2,4,8,16,32,64,20449,13468,39377,128,256,512,1024,2048,4096] (by decide)
  · apply (E3CanonicalTransport.original _).mp
    have eq:E3CanonicalTransport.canonical (source 2 1 41)=E3CanonicalTransport.canonical E3TwoPairsExamples.q1:=by decide
    change E3AllLengths.bound (E3CanonicalTransport.canonical (source 2 1 41))
    rw [eq]
    exact (E3CanonicalTransport.original _).mpr E3TwoPairsExamples.original1
  · exact E3FixedWidthCompiler.certified _ (by decide) 65535 [65534,65533,65531,65527,65519,65503,65471,64511,63487,61439,57343,49151,32767,495,13506,34079] [1,2,4,8,16,32,64,45296,26285,16272,128,256,512,1024,2048,4096] (by decide)
end E3TwoPairFinite
