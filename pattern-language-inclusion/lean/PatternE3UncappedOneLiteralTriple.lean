import PatternE3OneLiteralSat0
import PatternE3OneLiteralSat1
import PatternE3OneLiteralSat2
import PatternE3OneLiteralSat3Reverse
import PatternE3OneLiteralLift
import PatternE3LiteralFamilies
namespace E3OneLiteralOriginal
open PatlangInclusionDepth
theorem saturated:E3OneLiteral.Saturated:=by
  intro p i j k;fin_cases p <;> first | exact E3OneLiteral.sat0 i j k | exact E3OneLiteral.sat1 i j k | exact E3OneLiteral.sat2 i j k | exact E3OneLiteral.sat3 i j k
/-- Uniform affine slice bound for arbitrary original nonerasing binary patterns with one
literal and one triply occurring variable. Neither singleton count nor labels are bounded. -/
theorem all_original (q:List (Sym Bool))(x:Nat)(he:excess q=3)
    (hl:(LiteralProjectionBoundary.literals q).length=1)(hx:q.count (.var x)=3):
    E3AllLengths.bound q:=all_original_of (E3OneLiteral.allEnds saturated) q x he hl hx
end E3OneLiteralOriginal
