import PatternE3TwoPairMirrorAll
import PatternE3TwoPairRawReduction
import PatternE3OneLiteralHistogram
import PatternE3UncappedOneLiteralTriple
namespace E3PairRaw
open PatlangInclusionDepth E3CanonicalTransport E3TwoPairFinite E3TwoPairMirror
def locations:List (Fin 5 × Fin 81):=(List.finRange 81).flatMap (fun g=>(List.finRange 5).map (fun p=>(p,g)))
def representatives:List (Fin 5 × Fin 81):=locations.filter (fun e=>representative e.1 e.2)
set_option maxRecDepth 40000
theorem exact_size:locations.length*3=1215 ∧ representatives.length*3=621:=by decide
theorem original_literal_of_621
 (H:∀p m g,representative p g=true→E3AllLengths.bound (source p m g))
 (q:List (PatlangInclusionDepth.Sym Bool))(ex:excess q=3)
 (literal:(LiteralProjectionBoundary.literals q).length=1):E3AllLengths.bound q:=by
 have one:q.length=(names q).length+1:=by
   have l:=E3OneLiteralOriginal.tokens_length q
   omega
 rcases histogram3 q ex one with ⟨x,t⟩|⟨x,y,xy,cx,cy⟩
 · exact E3OneLiteralOriginal.all_original q x ex literal t
 · exact original_of_saturated (all_of_representatives H) q x y xy ex one cx cy
end E3PairRaw
