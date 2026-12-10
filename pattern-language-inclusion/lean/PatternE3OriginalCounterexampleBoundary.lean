import PatternE3OriginalLiteralScientific
import PatternE3FullOriginalTriplePair
namespace E3NecessaryResidual
open PatlangInclusionDepth LiteralProjectionBoundary E3OriginalRuns E3UncappedFour E3CanonicalTransport E3PureRuns
open E3LiteralScientific E3PairScientific E3PureOrders E3PureOrbit E3ExactManifest
/-- The fully replayed 3+2 bank applies on the original binary word: no singleton condition
or claimed global bank for the 2+2+2 case is supplied by the caller. -/
theorem pure_three_two (q:List (Sym Bool))(e:excess q=3)(pure:(literals q).length=0)
 (x y:Nat)(xy:x≠y)(cx:q.count (.var x)=3)(cy:q.count (.var y)=2):E3AllLengths.bound q:=by
 let s:=names q
 have len:s.length=q.length:=by change (names q).length=q.length;rw [E3OneLiteralOriginal.tokens_length q,pure,Nat.add_zero]
 have restoreQ:sy s=q:=restore q len
 have C:(patVars (sy s)).card=(patVars q).card:=congrArg Finset.card (name_vars q)
 have gap:s.length=(patVars (sy s)).card+3:=by unfold excess at e;omega
 have X:s.count x=3:=(name_count q x).trans cx
 have Y:s.count y=2:=(name_count q y).trans cy
 have live:∀j∈[x,y],j∈s:=by intro j h;simp only [List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl <;> apply List.count_pos_iff.mp <;> omega
 have budget:(([x,y]:List Nat).map s.count).sum+(patVars (sy s)).card=s.length+([x,y]:List Nat).length:=by simp [X,Y];omega
 have single:=exclusive [x,y] s (by simp [xy]) live budget
 let w:=(s.filter (·∈[x,y])).map ([x,y]:List Nat).idxOf
 have wm:w∈orders2:=classify_named s x y xy X Y
 let j:=orders2.idxOf w
 have hj:j<10:=List.idxOf_lt_length_iff.mpr wm
 have hj':mir reflect2 j<10:=by
   have aux:∀i:Fin 10,mir reflect2 i.val<10:=by decide
   exact aux ⟨j,hj⟩
 have wk:keyAt orders2 j=w:=by simp [keyAt,j,List.getElem?_idxOf wm]
 rw [←restoreQ]
 exact E3PairScientific.raw j hj (E3FinalBank.bank2 j hj) (E3FinalBank.bank2 _ hj') s x y xy wk.symm single
/-- A putative strict-inclusion exception at excess up to 3 has one of two explicitly named
broader-pattern types on the ORIGINAL arbitrary alphabet, not only on compressed binary images. -/
theorem any_failure {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p q:List (Sym α)}(hp:p≠[])
 (e:excess q≤3)(inc:patLang α p ⊂ patLang α q)(fail:¬luoMeasure q<luoMeasure p):
 p.length=q.length+2 ∧ excess q=3 ∧ excess p=1 ∧
 (((literals q).length=1 ∧ ∃x y:Nat,x≠y ∧ q.count (.var x)=2 ∧ q.count (.var y)=2) ∨
 ((literals q).length=0 ∧ ∃x y z:Nat,x≠y ∧ x≠z ∧ y≠z ∧ q.count (.var x)=2 ∧ q.count (.var y)=2 ∧ q.count (.var z)=2)):=by
 rcases excess_le_three_all_delta_dichotomy ne hp e inc with done|exc
 · exact (fail done).elim
 refine ⟨exc.1,exc.2.1,exc.2.2.1,?_⟩
 let B:=binarizePat a q
 have E:excess B=3:=(excess_binarizePat a q).trans exc.2.1
 have ll:(literals B).length=(literals q).length:=literal_length_binary a q
 have counts (x:Nat):B.count (.var x)=q.count (.var x):=occurrence_binary a q x
 have forbidden:¬E3AllLengths.bound B:=by intro h;exact fail (all_alphabet_delta_two_strict_monotonicity_of_affineBound ne exc.1 h inc)
 by_cases zero:(literals B).length=0
 · right;refine ⟨ll.symm.trans zero,?_⟩
   rcases E3PairRaw.pure_histogram B E zero with ⟨x,X⟩|⟨x,y,xy,X,Y⟩|⟨x,y,z,xy,xz,yz,X,Y,Z⟩
   · exact (forbidden (all_original_four_occurrences B x E X)).elim
   · exact (forbidden (pure_three_two B E zero x y xy X Y)).elim
   · exact ⟨x,y,z,xy,xz,yz,(counts x).symm.trans X,(counts y).symm.trans Y,(counts z).symm.trans Z⟩
 by_cases one:(literals B).length=1
 · left;refine ⟨ll.symm.trans one,?_⟩
   have L:B.length=(names B).length+1:=by have l:=E3OneLiteralOriginal.tokens_length B;omega
   rcases E3PairRaw.histogram3 B E L with ⟨x,X⟩|⟨x,y,xy,X,Y⟩
   · exact (forbidden (E3OneLiteralOriginal.all_original B x E one X)).elim
   · exact ⟨x,y,xy,(counts x).symm.trans X,(counts y).symm.trans Y⟩
 · exact (forbidden (E3LiteralSubsequence.e3_any_two_literals B E (by omega))).elim
end E3NecessaryResidual
