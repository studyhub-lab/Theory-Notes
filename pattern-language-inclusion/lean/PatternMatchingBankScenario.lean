import PatternPhysicalEdgeContradiction
import PatternPhysicalLiveGaps
namespace PatternMatchingBankScenario
open PatlangInclusionDepth E3ShortPureBank PatternActualMatchBudget PatternTrueLayoutDispatch PatternBankGeometry PatternOriginalPrefixDebt PatternOriginalRepeatedShift
abbrev Seg:=Nat×List Nat
def gs (x y j:Nat):Nat:=(if x≤j then 1 else 0)+(if y≤j then 1 else 0)
def rs (o:List Nat)(v j:Nat):Nat:=(if whereFirst o v<j then 1 else 0)+(if whereLast o v<j then 1 else 0)
theorem gap_layout (o g:List Nat)(x y:Nat)(hx:x∈gapsLive g)(hy:y∈gapsLive g):
 edges o (positions g) (gs x y) none∈scenarios o g:=by
 have ordered (x y:Nat)(a:x∈gapsLive g)(b:y∈gapsLive g)(c:x≤y):
   edges o (positions g) (gs x y) none∈scenarios o g:=by
   unfold scenarios
   apply List.mem_append_left
   apply List.mem_flatMap.mpr
   exact ⟨x,a,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨b,by simpa using c⟩,rfl⟩⟩
 by_cases le:x≤y
 · exact ordered x y hx hy le
 · have eq:gs x y=gs y x:=by funext j;exact Nat.add_comm _ _
   rw [eq];exact ordered y x hy hx (by omega)
theorem class_layout (o g:List Nat)(x:Fin 3):edges o (positions g) (rs o x.val) (some x.val)∈scenarios o g:=by
 unfold scenarios
 apply List.mem_append_right
 exact List.mem_map.mpr ⟨x.val,List.mem_range.mpr x.isLt,rfl⟩
theorem long_window (o:List Nat)(x v:Fin 3)(j:Nat)(mem:j∈[whereFirst o v.val,whereLast o v.val])(h:Nat)
 (p:h=0 ∨ (some x.val=some v.val ∧ h=1)):rs o x.val j+h≤2:=by
 rcases p with rfl|⟨a,rfl⟩
 · unfold rs;split_ifs <;> omega
 · have eq:x=v:=Fin.ext (Option.some.inj a);subst x
   simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
   rcases mem with rfl|rfl <;> unfold rs <;> split_ifs <;> omega
/-- A genuine positive match must satisfy some specific scenario emitted by
the finite bank. Both allocation cases are decoded from the actual source,
and both exterior gaps, nonempty interiors, and either order of the two added
singletons are covered. No certificate or layout soundness axiom. -/
theorem physical_match_forces_scenario (g:GroundSubst Bool)(u:List Nat)(z:List Seg)(sz:z.length=6)
 (o:List Nat)(ok:o∈canonicalOrders)(names:Nat→Nat)(ids:z.map Prod.fst=o.map names)
 (len:(evalPat g (spell (splice u z))).length=(splice u z).length+2)
 (m w:Nat)(vals:∀k:Fin 5,(gaps m).getD k.val 0=min 2 (1+(z[k.val]'(by omega)).2.length))
 (F:Nat→Bool)(obs:∀i:Fin (evalPat g (spell (splice u z))).length,(evalPat g (spell (splice u z)))[i]=F i.val)
 (liftC:∀j:Fin 6,∀h≤2,F ((splice u (z.take j.val)).length+h)=w.testBit ((positions (gaps m)).getD j.val 0+h)):
 ∃E∈scenarios o (gaps m),bitsOK w E=false:=by
 rcases source_layouts g u z names o ok ids len with ⟨marks,x,y,G⟩|⟨x,marks,G⟩
 · have X:0<(gapMass g u z).get x:=by rw [G];split_ifs <;> omega
   have Y:0<(gapMass g u z).get y:=by rw [G];split_ifs <;> omega
   have a:=PatternPhysicalLiveGaps.actual_positive_live g u z sz m vals x X
   have b:=PatternPhysicalLiveGaps.actual_positive_live g u z sz m vals y Y
   refine ⟨_,gap_layout o (gaps m) x.val y.val a b,?_⟩
   apply PatternPhysicalEdgeContradiction.original_matched_edges g u z sz o ok names ids _ w F _ _ obs _ _ _ liftC
   · intro j;exact actual_gap_shift g u z o names ok ids marks x y G j.val (by omega)
   · intro v h hh;rcases hh with rfl|bad
     · exact List.length_pos_iff.mpr (g.nonempty _)
     · simp at bad
   · intro v j h l p
     rcases p with rfl|bad
     · unfold gs;split_ifs <;> omega
     · simp at bad
 · refine ⟨_,class_layout o (gaps m) x,?_⟩
   apply PatternPhysicalEdgeContradiction.original_matched_edges g u z sz o ok names ids _ w F _ _ obs _ _ _ liftC
   · intro j;exact actual_class_shift g u z o names ok ids x marks G j (by omega)
   · intro v h hh;rcases hh with rfl|⟨eq,rfl⟩
     · exact List.length_pos_iff.mpr (g.nonempty _)
     · have e:x=v:=Fin.ext (Option.some.inj eq);subst v
       have H:=marks x
       simp only [ite_true,eq_self] at H
       change (g.toFun (names x.val)).length-1=1 at H;omega
   · exact long_window o x
end PatternMatchingBankScenario
