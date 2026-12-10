import PatternE3OriginalLiteralScientific
import PatternE3CheckedAllLiteral
namespace E3LiteralScientific
open PatlangInclusionDepth LiteralProjectionBoundary
/-- Covers every positive literal count in the arbitrary-alphabet original language, whether
or not the three-pair variable-only jobs have finished. No finite-bank argument in its type. -/
theorem every_original_with_literal {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p q:List (Sym α)}
 (hp:p≠[])(e:excess q≤3)(literal:0<(literals q).length)(inc:patLang α p ⊂ patLang α q):
 luoMeasure q<luoMeasure p:=
 strict_with_literal_of_keys E3FinalBank.literalKeys ne hp e literal inc
theorem counterexample_would_be_literal_free {α:Type}[DecidableEq α]{a b:α}(ne:a≠b)
 {p q:List (Sym α)}(hp:p≠[])(e:excess q≤3)(inc:patLang α p ⊂ patLang α q)
 (failure:¬luoMeasure q<luoMeasure p):literals q=[]:=by
 by_contra h
 have pos:0<(literals q).length:=List.length_pos_iff.mpr h
 exact failure (every_original_with_literal ne hp e pos inc)
end E3LiteralScientific
