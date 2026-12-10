import PatternE3RawOriginalTwoNamePair
namespace E3PairScientific
open PatlangInclusionDepth E3OriginalRuns E3PureRuns
theorem pair_excess (s:List Nat)(x y:Nat)(xy:x≠y)(cx:s.count x=3)(cy:s.count y=2)
 (single:∀j∈s,j∉[x,y]→s.count j=1):excess (sy s)=3:=by
 have live:∀j∈[x,y],j∈s:=by
   intro j hj;simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
   rcases hj with rfl|rfl <;> apply List.count_pos_iff.mp <;> omega
 have nd:([x,y]:List Nat).Nodup:=by simp [xy]
 obtain ⟨l,c⟩:=remove_budget [x,y] s nd live
 have uni:(remove [x,y] s).Nodup:=(List.nodup_append.mp (single_fresh [x,y] s nd single)).2.1
 rw [E3PairRaw.card_sy,List.toFinset_card_of_nodup uni] at c
 simp at l c
 unfold excess
 have sl:(sy s).length=s.length:=by simp [sy]
 omega
open E3PureOrbit E3PureOrders
theorem strict_pair {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p:List (Sym α)}(non:p≠[])
 (i:Nat)(hi:i<10)(left:Row i)(right:Row (mir reflect2 i))(s:List Nat)(x y:Nat)(xy:x≠y)
 (cx:s.count x=3)(cy:s.count y=2)(order:(s.filter (·∈[x,y])).map ([x,y]:List Nat).idxOf=keyAt orders2 i)
 (single:∀j∈s,j∉[x,y]→s.count j=1)
 (inc:patLang α p ⊂ patLang α (s.map (Sym.var (α:=α)))):
 luoMeasure (s.map (Sym.var (α:=α)))<luoMeasure p:=by
 let q:=s.map (Sym.var (α:=α))
 have bs:binarizePat a q=sy s:=by simp [q,binarizePat,sy,List.map_map,Function.comp_def,binarizeSym]
 have eq:excess q=3:=by rw [←excess_binarizePat a q,bs];exact pair_excess s x y xy cx cy single
 exact raw_strict i hi left right ne non (show excess q≤3 by omega) inc s bs x y xy order single
end E3PairScientific
