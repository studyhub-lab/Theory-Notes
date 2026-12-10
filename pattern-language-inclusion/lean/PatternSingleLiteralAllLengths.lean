import PatternE3OneLiteralTargetAgainstPure
namespace PatternSingleLiteralAllLengths
open PatlangInclusionDepth LiteralProjectionBoundary E3LiteralTargetExclusion
private theorem fixed_only {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p q:List (Sym α)}{c:α}
 (one:literals p=[c])(inc:shortestSlice α p⊆patLang α q):literals q=[] ∨ literals q=[c]:=by
 have bound (d:α):(literals q).count d≤[c].count d:=by
   obtain ⟨z,zd⟩:∃z:α,d≠z:=by by_cases e:d=a;exact ⟨b,e ▸ ne⟩;exact ⟨a,e⟩
   simpa [one] using each_fixed_count_necessary p q inc d z zd
 have only (d:α)(hd:d∈literals q):d=c:=by
   by_contra no
   have hh:=List.count_pos_iff.mpr hd
   have x:=bound d
   have dc : c ≠ d := fun h => no h.symm
   simp [List.count_cons,dc,no] at x
   omega
 cases h:literals q with
 | nil=>exact Or.inl rfl
 | cons d t=>
   have dc:=only d (by simp [h]);subst d
   cases t with
   | nil=>exact Or.inr rfl
   | cons e l=>
     have ec:=only e (by simp [h]);subst e
     have x:=bound c
     simp [h,List.count_cons] at x
private def relax {α:Type}(x:Nat):List (Sym α)→List (Sym α)
 | []=>[]
 | .var i::p=>.var i::relax x p
 | .const _::p=>.var x::relax x p
private theorem model {α:Type}(x:Nat)(q:List (Sym α)):
 (relax x q).length=q.length ∧ IsTerminalFree (relax x q) ∧
 patVars (relax x q)=if literals q=[] then patVars q else insert x (patVars q):=by
 induction q with
 | nil=>simp [relax,patVars,literals,IsTerminalFree]
 | cons t q ih=>
   obtain ⟨l,tfree,v⟩:=ih
   cases t with
   | const c=>by_cases h:literals q=[] <;> simp [relax,patVars,literals,l,tfree,v,h,IsTerminalFree]
   | var y=>by_cases h:literals q=[] <;> simp [relax,patVars,literals,l,tfree,v,h,IsTerminalFree,Finset.insert_comm]
private theorem loosen {α:Type}(x:Nat)(c:α)(q:List (Sym α))(fresh:x∉patVars q)
 (one:∀d∈literals q,d=c):patLang α q⊆patLang α (relax x q):=by
 rintro w ⟨h,rfl⟩
 let g:GroundSubst α:=⟨fun i=>if i=x then [c] else h.toFun i,by intro i;by_cases e:i=x <;> simp [e,h.nonempty]⟩
 refine ⟨g,?_⟩
 induction q with
 | nil=>rfl
 | cons s q ih=>
   cases s with
   | const d=>
     have dc:=one d (by simp [literals]);subst d
     have T:=ih fresh (fun z hz=>one z (by simp [literals,hz]))
     change g.toFun x ++ evalPat g (relax x q) = [c] ++ evalPat h q
     rw [T]; simp [g]
   | var j=>
     have jx:j≠x:=by intro e;subst j;exact fresh (by simp [patVars])
     have fq:x∉patVars q:=fun hh=>fresh (Finset.mem_insert_of_mem hh)
     have T:=ih fq one
     change (g.toFun j ++ evalPat g (relax x q))=h.toFun j++evalPat h q
     rw [T];simp [g,jx]
private theorem tf_of_nil {α:Type}(q:List (Sym α))(z:literals q=[]):IsTerminalFree q:=by
 induction q with
 | nil=>trivial
 | cons t q ih=>cases t with
    | const c=>simp [literals] at z
    | var x=>exact ih z
/-- The narrow pattern has ONE literal, otherwise fresh singletons. There is NO bound
on the broad pattern's length or excess and the original alphabet may be exactly binary. -/
theorem single_fixed_lower_arbitrary_upper {α:Type}[DecidableEq α]{a b:α}(ne:a≠b)
 {p q:List (Sym α)}{c:α}(one:literals p=[c])(ep:excess p=1)(inc:patLang α p⊂patLang α q):
 luoMeasure q<luoMeasure p:=by
 have sub:shortestSlice α p⊆patLang α q:=fun _ h=>inc.1 h.1
 have len:=length_le_of_patLang_sub a inc.1
 by_cases equal:p.length=q.length
 · exact (equal_length_strict_monotonicity ne equal inc).2
 have P:=luoMeasure_eq_length_add_excess p
 rcases fixed_only ne one sub with pure|terminal
 · by_cases z:excess q=0
   · have Q:=luoMeasure_eq_length_add_excess q;omega
   · have h:=pure_upper_measure_lt_single_literal_length ne one ep (tf_of_nil q pure) (by omega) sub
     omega
 · let x:=freshBase q
   have fx:x∉patVars q:=fun h=>Nat.lt_irrefl _ (lt_freshBase_of_mem_patVars h)
   obtain ⟨L,T,V⟩:=model x q
   rw [if_neg (by simp [terminal])] at V
   have va:=congrArg Finset.card V
   rw [Finset.card_insert_of_notMem fx] at va
   have K:=patVars_card_le_length (relax x q)
   have shift:luoMeasure q=luoMeasure (relax x q)+1:=by unfold luoMeasure;omega
   have sq:=loosen x c q fx (by intro d hd;simpa [terminal] using hd)
   by_cases z:excess (relax x q)=0
   · have Q:=luoMeasure_eq_length_add_excess (relax x q);omega
   · have h:=pure_upper_measure_lt_single_literal_length ne one ep T (by omega) (fun _ h=>sq (sub h))
     omega
/-- The ORIGINAL arbitrary-alphabet all-length positive-terminal branch of E≤3. This
proof never assumes or imports the 621 one-literal affine cases. -/
theorem every_positive_literal_upper_excess_three {α:Type}[DecidableEq α]{a b:α}(ne:a≠b)
 {p q:List (Sym α)}(hp:p≠[])(E:excess q≤3)(pos:0<(literals q).length)
 (inc:patLang α p⊂patLang α q):luoMeasure q<luoMeasure p:=by
 by_contra fail
 have e:=E3NecessaryResidual.any_failure ne hp E inc fail
 have ep:=e.2.2.1
 have pb:=literal_budget p
 have size:(literals p).length≤1:=by unfold excess at ep;omega
 obtain ⟨c,cm⟩:=List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
 obtain ⟨d,nd⟩:∃d:α,c≠d:=by by_cases h:c=a;exact ⟨b,h ▸ ne⟩;exact ⟨a,h⟩
 have K:=each_fixed_count_necessary p q (fun _ h=>inc.1 h.1) c d nd
 have J:=List.count_pos_iff.mpr cm
 have positive:(literals p).length>0:=by
   by_contra zero
   have Z:literals p=[]:=List.length_eq_zero_iff.mp (by omega)
   simp [Z] at K;omega
 obtain ⟨ch,hit⟩:=List.length_eq_one_iff.mp (show (literals p).length=1 by omega)
 exact fail (single_fixed_lower_arbitrary_upper ne hit ep inc)
end PatternSingleLiteralAllLengths
