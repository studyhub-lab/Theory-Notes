import PatternThreeMasksGenuineMissing
import PatternRawSixCanonical
import PatternE3FullOriginalWithLiteral
import PatternE3OneLiteralTargetAgainstPure
import PatternExcessFourClosure
namespace E3CompleteOriginal
open PatlangInclusionDepth LiteralProjectionBoundary E3CanonicalTransport E3LiteralScientific
open PatternActualMatchBudget E3UncappedFour
theorem no_literals_is_pure {α:Type}(s:List (Sym α))(h:literals s=[]):IsTerminalFree s:=by
 induction s with
 | nil=>trivial
 | cons t s ih=>cases t with
   | var j=>exact ih h
   | const a=>simp [literals] at h
/-- Original nonerasing pattern languages on every alphabet possessing two distinct
letters, unrestricted lengths and number of literals. Not an affine-height theorem.
The three-pair branch uses three words canonically read on the actual spelling. -/
theorem all_upper_excess_at_most_three {α:Type}[DecidableEq α]{a b:α}(ne:a≠b)
 {p q:List (Sym α)}(non:p≠[])(E:excess q≤3)(inc:patLang α p⊂patLang α q):
 luoMeasure q<luoMeasure p:=by
 by_contra bad
 have zq:=E3LiteralScientific.counterexample_would_be_literal_free ne non E inc bad
 have zl:(literals q).length=0:=by rw [zq];rfl
 have zp:=E3LiteralTargetExclusion.terminal_free_exception_implies_pure_target ne non E zl inc bad
 obtain ⟨len,_,ep,k⟩:=E3NecessaryResidual.any_failure ne non E inc bad
 rcases k with ⟨one,_⟩|⟨_,x,y,z,xy,xz,yz,cx,cy,cz⟩
 · omega
 let p':=binarizePat a p
 let q':=binarizePat a q
 have q'l:(literals q').length=0:=(literal_length_binary a q).trans zl
 have p'l:(literals p').length=0:=by rw [literal_length_binary a p,zp];rfl
 have p't:=no_literals_is_pure p' (List.length_eq_zero_iff.mp p'l)
 have e':excess p'≤1:=by change excess (binarizePat a p)≤1;rw [excess_binarizePat,ep]
 let s:=names q'
 have sl:s.length=q'.length:=by change (names q').length=q'.length;rw [E3OneLiteralOriginal.tokens_length q',q'l,Nat.add_zero]
 have eq:spell s=q':=restore q' sl
 have c (j:Nat):s.count j=q.count (.var j):=(name_count q' j).trans (occurrence_binary a q j)
 obtain ⟨u,seg,o,f,sz,ok,ids,src⟩:=PatternRawSixCanonical.raw_source s x y z xy xz yz ((c x).trans cx) ((c y).trans cy) ((c z).trans cz)
 have lens:p'.length=(splice u seg).length+2:=by
   rw [←src,sl];simpa only [p',q',binarizePat,List.length_map] using len
 have miss:=PatternThreeMasksGenuineMissing.original_binary_separation u seg sz o ok f ids p' p't e' lens
 rw [←src,eq] at miss
 exact miss (PatternExcessFourClosure.original_binary_sub ne inc.1)
end E3CompleteOriginal
