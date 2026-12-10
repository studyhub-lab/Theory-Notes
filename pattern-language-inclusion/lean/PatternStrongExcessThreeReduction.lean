import PatternOriginalSmallExcessDichotomy
import PatternCompressionAudit
namespace E3AllLengths
open PatlangInclusionDepth
def bound (q:List (Sym Bool)):Prop:=HasAffineBound (q.length+2) (PatternCompressionAudit.twoStepSlice Bool q) ((patVars q).card+3)
def Reduced:Prop:=∀q:List (Sym Bool),excess q=3→HasNoThreeAdjSingletons q→q.length≤20→bound q
theorem lift (checked:Reduced)(q:List (Sym Bool))(he:excess q=3):bound q:=by
  by_cases n:HasNoThreeAdjSingletons q
  · exact checked q he n (by have len:=(compressed_length_le_six_excess_add_two n).2;omega)
  · obtain ⟨l,r,a,b,c,eq,ab,ac,bc,a1,a2,b1,b2,c1,c2⟩:=split_of_not_hasNoThreeAdjSingletons n
    let small:=l++[Sym.var a,Sym.var b]++r
    have hs:excess small=3:=by
      rw [←he,eq];exact PatternCompressionAudit.excess_three_singleton_compress ab ac bc a1 a2 b1 b2 c1 c2
    have decr:small.length<q.length:=by rw [eq];simp [small]
    have prev:=lift checked small hs
    rw [eq];exact (PatternCompressionAudit.twoStepSlice_hasAffineBound_three_singleton_iff ab ac bc a1 a2 b1 b2 c1 c2).2 prev
termination_by q.length
theorem main_if_reduced (checked:Reduced){α:Type}[DecidableEq α]{a b:α}(ne:a≠b)
    {p q:List (Sym α)}(non:p≠[])(ex:excess q≤3)(inc:patLang α p⊂patLang α q):luoMeasure q<luoMeasure p:=by
  rcases excess_le_three_all_delta_dichotomy ne non ex inc with yes|⟨_,_,_,p0,q0,_,n,len,_,E,_,_,no⟩
  · exact yes
  · exact False.elim (no (checked q0 E n len))
end E3AllLengths
