import PatternE3OriginalTriplePairCounts
namespace E3PairScientific
open PatlangInclusionDepth E3OriginalRuns E3PureOrbit E3PureOrders E3PureRuns E3ExactManifest
/-- The two repeated-variable order is inferred, never asserted by the caller. -/
theorem classify_named (s:List Nat)(x y:Nat)(xy:x≠y)(cx:s.count x=3)(cy:s.count y=2):
 ((s.filter (·∈[x,y])).map ([x,y]:List Nat).idxOf) ∈ orders2:=by
 let m:=s.filter (·∈[x,y])
 have perm:m.Perm [x,x,x,y,y]:=by
   apply List.perm_iff_count.mpr
   intro a
   by_cases h:a=x
   · subst a
     have k:m.count x=s.count x:=by apply List.count_filter;simp
     simp [k,cx,xy,Ne.symm xy]
   by_cases g:a=y
   · subst a
     have k:m.count y=s.count y:=by apply List.count_filter;simp
     simp [k,cy,xy,Ne.symm xy]
   have absent:a∉m:=by
     intro z
     have z':a∈[x,y]:=by simpa [m] using (List.mem_filter.mp z).2
     simp [h,g] at z'
   rw [List.count_eq_zero.mpr absent]
   simp [h,g,Ne.symm h,Ne.symm g]
 let w:=m.map ([x,y]:List Nat).idxOf
 have eq:(w.Perm [0,0,0,1,1]):=by
   have b:(x==y)=false:=beq_eq_false_iff_ne.mpr xy
   simpa [w,List.idxOf_cons,b] using perm.map (([x,y]:List Nat).idxOf)
 have len:w.length=5:=eq.length_eq
 have h0:w.count 0=3:=(eq.count_eq 0).trans (by decide)
 have h1:w.count 1=2:=(eq.count_eq 1).trans (by decide)
 have vals:∀z∈w,z<2:=by
   intro z hz
   have m':z∈[0,0,0,1,1]:=eq.mem_iff.mp hz
   simp only [List.mem_cons,List.not_mem_nil,or_false] at m'
   omega
 obtain out|bad:=all_orders 2 w (Or.inl ⟨rfl,h0,h1⟩) len vals
 · exact out.2
 · exact False.elim (by have a:=bad.1;omega)
theorem every_triple_pair_if_rows (bank:Bank 2 4 orders2)
 {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p:List (Sym α)}(non:p≠[])(s:List Nat)(x y:Nat)(xy:x≠y)
 (cx:s.count x=3)(cy:s.count y=2)(single:∀j∈s,j∉[x,y]→s.count j=1)
 (inc:patLang α p ⊂ patLang α (s.map (Sym.var (α:=α)))):
 luoMeasure (s.map (Sym.var (α:=α)))<luoMeasure p:=by
 let w:=(s.filter (·∈[x,y])).map ([x,y]:List Nat).idxOf
 have wm:w∈orders2:=classify_named s x y xy cx cy
 let j:=orders2.idxOf w
 have hj:j<10:=List.idxOf_lt_length_iff.mpr wm
 have hj':mir reflect2 j<10:=by
   have aux:∀i:Fin 10,mir reflect2 i.val<10:=by decide
   exact aux ⟨j,hj⟩
 have wk:keyAt orders2 j=w:=by simp [keyAt,j,List.getElem?_idxOf wm]
 exact strict_pair ne non j hj (bank j hj) (bank _ hj') s x y xy cx cy wk.symm single inc
end E3PairScientific
