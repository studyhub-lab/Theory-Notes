import PatternOriginalSmallExcessDichotomy
namespace PatternExcessFourClosure
open PatlangInclusionDepth
/-- Binarization transfers ALL original included words into the upper language;
the lower constants are lifted via the original spelling, so they need not all
belong to a chosen two-letter subalphabet. -/
theorem original_binary_sub {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p q:List (Sym α)}
 (sub:patLang α p⊆patLang α q):
 patLang Bool (binarizePat a p)⊆patLang Bool (binarizePat a q):=by
 rintro w ⟨h,rfl⟩
 have m:evalPat (liftSubstFromBool a b h) p ∈patLang α q:=sub ⟨_,rfl⟩
 obtain ⟨g,hg⟩:=m
 refine ⟨pushSubstToBool a g,?_⟩
 rw [←map_toBit_evalPat a g q,hg,map_toBit_evalPat_lift ne h p]
def slice (n:Nat)(q:List (Sym Bool)):Set (List Bool):={w|w∈patLang Bool q ∧ w.length=n}
/-- True language inclusion forces the lower variable count below ANY valid
affine dimension bound on the appropriate original shortest-length layer. -/
theorem var_bound {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p q:List (Sym α)}
 (sub:patLang α p⊆patLang α q)(k:Nat)
 (B:HasAffineBound p.length (slice p.length (binarizePat a q)) k):
 (patVars p).card≤k:=by
 let p':=binarizePat a p
 have K (w:List Bool)(h:w∈shortestWordsFinset p'):w∈slice p.length (binarizePat a q):=by
   have X:=(mem_shortestWordsFinset_iff p' w).mp h
   exact ⟨original_binary_sub ne sub X.1,by simpa [p'] using X.2⟩
 have C:=B.2 (shortestWordsFinset p') K (shortestWordsFinset_isXor3Closed p')
 rw [shortestWordsFinset_card] at C
 have V:=(Nat.pow_le_pow_iff_right (by decide:1<(2:Nat))).mp C
 simpa [p'] using V
/-- These are precisely, not merely necessary consequences of, the two
unbounded binary-slice upper bounds needed in our E(q)=4 application. The
upper bounds themselves are parameters, not silently counted as Lean proofs. -/
theorem original_four_of_slices {α:Type}[DecidableEq α]{a b:α}(ne:a≠b)
 {p q:List (Sym α)}(non:p≠[])(eq4:excess q=4)(inc:patLang α p⊂patLang α q)
 (D2:let n:=q.length+2; HasAffineBound n (slice n (binarizePat a q)) (n-3))
 (D3:let n:=q.length+3; HasAffineBound n (slice n (binarizePat a q)) (n-2)):
 luoMeasure q<luoMeasure p:=by
 by_cases small:p.length≤q.length+1
 · exact delta_le_one_all_excess_strict_monotonicity ne small inc
 by_cases zero:excess p=0
 · exact cofinite_all_excess_strict_monotonicity ne non zero inc
 rw [luoMeasure_eq_length_add_excess q,luoMeasure_eq_length_add_excess p]
 have v:=patVars_card_le_length p
 by_cases h2:p.length=q.length+2
 · have A:HasAffineBound p.length (slice p.length (binarizePat a q)) (p.length-3):=by rw [h2];exact D2
   have t:=var_bound ne inc.1 _ A
   unfold excess at zero ⊢
   have e: q.length-(patVars q).card=4:=eq4
   omega
 by_cases h3:p.length=q.length+3
 · have A:HasAffineBound p.length (slice p.length (binarizePat a q)) (p.length-2):=by rw [h3];exact D3
   have t:=var_bound ne inc.1 _ A
   unfold excess at zero ⊢
   have e: q.length-(patVars q).card=4:=eq4
   omega
 omega
end PatternExcessFourClosure
