import PatternE3ExactResidualTransfer
namespace E3LiteralScientific
open PatlangInclusionDepth LiteralProjectionBoundary
theorem literal_length_binary {α:Type}[DecidableEq α](a:α)(q:List (Sym α)):
 (literals (binarizePat a q)).length=(literals q).length:=by
 induction q with
 | nil=>rfl
 | cons t q ih=>cases t <;> simpa [binarizePat,binarizeSym,literals] using ih
theorem occurrence_binary {α:Type}[DecidableEq α](a:α)(q:List (Sym α))(x:Nat):
 (binarizePat a q).count (.var x)=q.count (.var x):=by
 induction q with
 | nil=>rfl
 | cons t q ih=>
   cases t with
   | const c=>simpa [binarizePat,binarizeSym,List.count_cons] using ih
   | var n=>
     by_cases h:n=x
     · subst n
       simpa [binarizePat,binarizeSym,List.count_cons] using ih
     · have k:((Sym.var n:Sym α)==Sym.var x)=false:=beq_eq_false_iff_ne.mpr (by simpa using h)
       have j:((Sym.var n:Sym Bool)==Sym.var x)=false:=beq_eq_false_iff_ne.mpr (by simpa using h)
       simpa [binarizePat,binarizeSym,List.count_cons,k,j] using ih
theorem strict_with_literal_of_keys (H:E3OriginalResidual.OneKeys)
 {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p q:List (Sym α)}(hp:p≠[])
 (e:excess q≤3)(contains:0<(literals q).length)(inc:patLang α p ⊂ patLang α q):
 luoMeasure q<luoMeasure p:=by
 rcases excess_le_three_all_delta_dichotomy ne hp e inc with done|exc
 · exact done
 · apply all_alphabet_delta_two_strict_monotonicity_of_affineBound ne exc.1 _ inc
   change E3AllLengths.bound (binarizePat a q)
   have E:excess (binarizePat a q)=3:=(excess_binarizePat a q).trans exc.2.1
   have length_eq:=literal_length_binary a q
   by_cases one:(literals q).length=1
   · exact E3PairRaw.original_literal_of_621 H _ E (length_eq.trans one)
   · exact E3LiteralSubsequence.e3_any_two_literals _ E (by omega)
/-- Original-alphabet strict descent has no table assumption for at least two literals, or
for exactly one literal together with a triply occurring variable. -/
theorem strict_literal_easy {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p q:List (Sym α)}
 (hp:p≠[])(e:excess q≤3)(kind:2≤(literals q).length ∨
 ((literals q).length=1 ∧ ∃x:Nat,q.count (.var x)=3))(inc:patLang α p ⊂ patLang α q):
 luoMeasure q<luoMeasure p:=by
 rcases excess_le_three_all_delta_dichotomy ne hp e inc with done|exc
 · exact done
 · apply all_alphabet_delta_two_strict_monotonicity_of_affineBound ne exc.1 _ inc
   change E3AllLengths.bound (binarizePat a q)
   have E:excess (binarizePat a q)=3:=(excess_binarizePat a q).trans exc.2.1
   have L:=literal_length_binary a q
   rcases kind with two|⟨one,x,count⟩
   · exact E3LiteralSubsequence.e3_any_two_literals _ E (by omega)
   · exact E3OneLiteralOriginal.all_original _ x E (L.trans one) ((occurrence_binary a q x).trans count)
end E3LiteralScientific
