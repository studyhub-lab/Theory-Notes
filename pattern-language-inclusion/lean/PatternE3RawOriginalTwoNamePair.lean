import PatternE3ArbitraryOriginalTwoNamePair
namespace E3PairScientific
open PatlangInclusionDepth E3GapWeave E3OriginalRuns E3PureOrbit E3PureRuns E3PureOrders E3ExactManifest
theorem raw (i:Nat)(hi:i<10)(h:Row i)(v:Row (mir reflect2 i))(s:List Nat)(x y:Nat)(xy:x≠y)
 (order:(s.filter (· ∈ [x,y])).map ([x,y]:List Nat).idxOf=keyAt orders2 i)
 (single:∀j∈s,j∉[x,y]→s.count j=1):E3AllLengths.bound (sy s):=by
 obtain ⟨a,ps,parse,marks_eq,fresh⟩:=original_decomposition [x,y] s (by simp [xy]) single
 have M:(marks ps).map ([x,y]:List Nat).idxOf=keyAt orders2 i:=by rwa [marks_eq]
 have L:(gaps ps).length=5:=by
   have k:=all_words_valid.1 _ (key_mem orders2 i hi)
   simpa only [gaps,marks,List.length_map] using (congrArg List.length M).trans k
 obtain ⟨mid,last,tail⟩:∃mid last,(gaps ps)=mid++[last]:=by
   rcases List.eq_nil_or_concat (gaps ps) with e|⟨l,z,e⟩
   · simp [e] at L
   · exact ⟨l,z,by simpa only [List.concat_eq_append] using e⟩
 have mlen:mid.length=4:=by rw [tail] at L;simp at L;omega
 rw [parse,tail]
 rw [tail] at fresh
 exact shell i hi h v x y xy (marks ps)
   (by intro j hj;rw [marks_eq] at hj;simpa using (List.mem_filter.mp hj).2) M a last mid mlen fresh
theorem raw_strict (i:Nat)(hi:i<10)(h:Row i)(v:Row (mir reflect2 i))
 {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p q:List (Sym α)}(non:p≠[])(ex:excess q≤3)(inc:patLang α p ⊂ patLang α q)
 (s:List Nat)(src:binarizePat a q=sy s)(x y:Nat)(xy:x≠y)
 (order:(s.filter (· ∈ [x,y])).map ([x,y]:List Nat).idxOf=keyAt orders2 i)(single:∀j∈s,j∉[x,y]→s.count j=1):
 luoMeasure q<luoMeasure p:=by
 rcases excess_le_three_all_delta_dichotomy ne non ex inc with done|exception
 · exact done
 · apply all_alphabet_delta_two_strict_monotonicity_of_affineBound ne exception.1 _ inc
   change E3AllLengths.bound (binarizePat a q)
   rw [src]
   exact raw i hi h v s x y xy order single
end E3PairScientific
