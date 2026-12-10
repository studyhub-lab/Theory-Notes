import PatternBankGeometry
import PatternEdgeBankIncompatibility
namespace PatternOriginalReadback
open PatlangInclusionDepth PatternActualMatchBudget PatternTrueLayoutDispatch E3ShortPureBank
abbrev Seg:=Nat×List Nat
theorem actual_get (g:GroundSubst Bool)(u:List Nat)(z:List Seg)(j:Fin z.length)(h:Nat)
 (lt:h<(g.toFun z[j].1).length):
 let s:=splice u (z.take j.val)
 (evalPat g (spell (splice u z)))[s.length+scalar (debt g) s+h]?=(g.toFun z[j].1)[h]? :=by
 dsimp only
 have p:=true_marked_bit g u (z.take j.val) (z.drop (j.val+1)) z[j].1 z[j].2 h lt
 have same:z.take j.val++(z[j].1,z[j].2)::z.drop (j.val+1)=z:=by
    change z.take j.val++(z[j.val].1,z[j.val].2)::z.drop (j.val+1)=z
    rw [Prod.eta,←List.drop_eq_getElem_cons j.isLt,List.take_append_drop]
 rwa [same] at p
theorem source_read (g:GroundSubst Bool)(u:List Nat)(z:List Seg)(j:Fin z.length)(h:Nat)
 (lt:h<(g.toFun z[j].1).length)(F:Nat→Bool)
 (obs:∀i:Fin (evalPat g (spell (splice u z))).length,
    (evalPat g (spell (splice u z)))[i]=F i.val):
 let s:=splice u (z.take j.val)
 F (s.length+scalar (debt g) s+h)=(g.toFun z[j].1)[h]:=by
 dsimp only
 let i:=(splice u (z.take j.val)).length+scalar (debt g) (splice u (z.take j.val))+h
 have eq:=actual_get g u z j h lt
 change (evalPat g (spell (splice u z)))[i]?=(g.toFun z[j].1)[h]? at eq
 rw [List.getElem?_eq_getElem lt] at eq
 obtain ⟨hi,val⟩:=List.getElem?_eq_some_iff.mp eq
 exact (obs ⟨i,hi⟩).symm.trans val
theorem mark_names (o:List Nat)(ok:o∈canonicalOrders)(v:Fin 3):
 whereFirst o v.val<6 ∧ whereLast o v.val<6 ∧ o.getD (whereFirst o v.val) 3=v.val ∧ o.getD (whereLast o v.val) 3=v.val:=by
 simp only [canonicalOrders,List.mem_cons,List.not_mem_nil,or_false] at ok
 rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert v <;> decide
theorem names_at (z:List Seg)(o:List Nat)(names:Nat→Nat)(eq:z.map Prod.fst=o.map names)
 (j:Fin z.length)(v:Nat)(hv:o.getD j.val 3=v):z[j].1=names v:=by
 have size:=congrArg List.length eq
 simp only [List.length_map] at size
 have oj:j.val<o.length:=by omega
 have eq':=(congrArg (fun s:List Nat=>s[j.val]?) eq)
 rw [←hv]
 exact (show z[j].1=names (o.getD j.val 3) from by
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem oj,List.getElem?_eq_getElem j.isLt] using eq')
end PatternOriginalReadback
