import PatternE3AllTriplePairReduction
import PatternE3CheckedRank2
namespace E3PairScientific
open PatlangInclusionDepth
/-- The entire original arbitrary-order 3+2 family, over all nontrivial alphabets and all
lengths; no finite table or certificate parameter in the statement. -/
theorem every_original_triple_pair {α:Type}[DecidableEq α]{a b:α}(ne:a≠b)
 {p:List (Sym α)}(non:p≠[])(s:List Nat)(x y:Nat)(xy:x≠y)
 (cx:s.count x=3)(cy:s.count y=2)(single:∀j∈s,j∉[x,y]→s.count j=1)
 (inc:patLang α p ⊂ patLang α (s.map (Sym.var (α:=α)))):
 luoMeasure (s.map (Sym.var (α:=α)))<luoMeasure p:=
 every_triple_pair_if_rows E3FinalBank.bank2 ne non s x y xy cx cy single inc
end E3PairScientific
