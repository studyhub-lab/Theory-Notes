import PatternE3PureFiniteGapReference
import PatternE3PureMarkedBudget
import PatternE3ExactResidualTransfer
namespace E3PureRuns
open PatlangInclusionDepth E3GapWeave E3CanonicalTransport E3OriginalRuns E3UncappedFour
/-- A short normal form for *arbitrarily long* original purely variable sources when the
indicated marked variables exhaust all three repeated-variable excess occurrences. -/
theorem raw_finite_profile_counted (xs s:List Nat)(nd:xs.Nodup)(live:∀x∈xs,x∈s)
 (budget:(xs.map s.count).sum+(patVars (sy s)).card=s.length+xs.length)
 (ex:s.length=(patVars (sy s)).card+3):
 ∃order ls:List Nat, order.length=xs.length+3 ∧ ls.length=order.length+1 ∧
 (∀j∈order,j<xs.length) ∧ (∀a∈ls,a≤2) ∧
 (∀x∈xs, order.count (xs.idxOf x)=s.count x) ∧
 (E3AllLengths.bound (sy s) ↔ E3AllLengths.bound (canonical xs.length order ls)):=by
 obtain ⟨u,ps,h,m,nd'⟩:=original_decomposition xs s nd (exclusive xs s nd live budget)
 let ss:=u::gaps ps
 let order:=(marks ps).map xs.idxOf
 let ds:=ss.map fun u=>min 2 u.length
 have mark:∀j∈marks ps,j∈xs:=by intro j hj;rw [m] at hj;simpa using (List.mem_filter.mp hj).2
 have sl:ss.length=(marks ps).length+1:=by simp [ss,marks,gaps]
 have B:=original_to_profile xs (marks ps) ss mark sl nd'
 have count:∀u:List Nat,(u.filter (·∈xs)).length+(remove xs u).length=u.length:=by
   intro u;induction u with
   | nil=>rfl
   | cons j u ih=>by_cases t:j∈xs <;> simp [remove,t] at ih ⊢ <;> omega
 have l:=(remove_budget xs s nd live).1
 have n:=count s
 have ol:order.length=xs.length+3:=by simp [order,m];omega
 refine ⟨order,ds,ol,?_,?_,?_,?_,?_⟩
 · simpa [ds,order] using sl
 · intro j hj;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hj
   exact List.idxOf_lt_length_iff.mpr (mark _ hi)
 · intro a ha;obtain ⟨_,_,rfl⟩:=List.mem_map.mp ha;omega
 · intro x hx
   have index_count (ms:List Nat)(only:∀j∈ms,j∈xs):(ms.map xs.idxOf).count (xs.idxOf x)=ms.count x:=by
     induction ms with
     | nil=>rfl
     | cons a tl ih=>
       have a' := only a (by simp)
       have tl':∀j∈tl,j∈xs:=fun j m=>only j (List.mem_cons_of_mem _ m)
       by_cases eq:a=x
       · subst a;simp [List.count_cons,ih tl']
       · have ne:xs.idxOf a≠xs.idxOf x:=by
           intro hh;have w:=congrArg (fun i:Nat=>xs[i]?) hh
           simp only [List.getElem?_idxOf a',List.getElem?_idxOf hx,Option.some.injEq] at w;exact eq w
         simp [List.count_cons,ih tl',eq,Ne.symm eq,ne,Ne.symm ne]
   change ((marks ps).map xs.idxOf).count _=_
   rw [index_count (marks ps) mark,m];apply List.count_filter;simpa using hx
 · rw [h];exact B
end E3PureRuns