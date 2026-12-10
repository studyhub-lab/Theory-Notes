import PatternSingleLiteralAllLengths
namespace E3OriginalOccurrenceCoordinates
open PatlangInclusionDepth
/-- For every actual nonerasing match at excess length D, the h-th letter of
a repeated name is read in the d+1 coordinate window of each original occurrence.
No alphabet or variable multiplicity restriction is needed for this lemma. -/
theorem within_window {α:Type}(g:GroundSubst α)(pre post:List (Sym α))(x h D:Nat)
 (lt:h<(g.toFun x).length)(total:(evalPat g (pre++(.var x::post))).length=pre.length+1+post.length+D):
 let shift:=(evalPat g pre).length-pre.length
 shift+h≤D ∧
 (evalPat g (pre++(.var x::post)))[pre.length+shift+h]?=(g.toFun x)[h]? :=by
 dsimp only
 have l:=evalPat_length_ge g pre
 have r:=evalPat_length_ge g post
 simp only [evalPat_append,evalPat_cons,evalSym,List.length_append] at total ⊢
 have idx:pre.length+((evalPat g pre).length-pre.length)+h=(evalPat g pre).length+h:=by omega
 refine ⟨by omega,?_⟩
 rw [idx,List.getElem?_append_right (by omega)]
 simp only [Nat.add_sub_cancel_left]
 exact List.getElem?_append_left lt
/-- If two occurrences have the same name in the same actual matched word,
their corresponding bits at the calculated window positions are equal. -/
theorem pair_equal {α:Type}(g:GroundSubst α)(q p r p' r':List (Sym α))(x h D:Nat)
 (A:q=p++(.var x::r))(B:q=p'++(.var x::r'))(len:(evalPat g q).length=q.length+D)
 (lt:h<(g.toFun x).length):
 (evalPat g q)[(evalPat g p).length+h]?=(evalPat g q)[(evalPat g p').length+h]? :=by
 have aux (s t:List (Sym α))(eq:q=s++(.var x::t)):
    (evalPat g q)[(evalPat g s).length+h]?=(g.toFun x)[h]? :=by
   have n:(evalPat g (s++(.var x::t))).length=s.length+1+t.length+D:=by
     rw [←eq,len,eq];simp;omega
   have f:=(within_window g s t x h D lt n).2
   rw [←eq] at f
   have L:=evalPat_length_ge g s
   rwa [show s.length+((evalPat g s).length-s.length)+h=(evalPat g s).length+h by omega] at f
 exact (aux p r A).trans (aux p' r' B).symm
end E3OriginalOccurrenceCoordinates
