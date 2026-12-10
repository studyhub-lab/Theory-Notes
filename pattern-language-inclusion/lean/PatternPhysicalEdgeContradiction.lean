import PatternOriginalReadback
namespace PatternPhysicalEdgeContradiction
open PatlangInclusionDepth PatternActualMatchBudget PatternOriginalReadback E3ShortPureBank
/-- If an original match were observed through the compact coloring, its
genuine first and last occurrences would force the bank's inequality test
to be false. The shift is the actual prefix mass. -/
theorem original_matched_edges (g:GroundSubst Bool)(u:List Nat)(z:List Seg)(sz:z.length=6)
 (o:List Nat)(ok:o∈canonicalOrders)(names:Nat→Nat)(ids:z.map Prod.fst=o.map names)
 (b:List Nat)(w:Nat)(F:Nat→Bool)(shift:Nat→Nat)(long:Option Nat)
 (obs:∀i:Fin (evalPat g (spell (splice u z))).length,(evalPat g (spell (splice u z)))[i]=F i.val)
 (matchShift:∀j:Fin 6,scalar (debt g) (splice u (z.take j.val))=shift j.val)
 (available:∀ v:Fin 3,∀h:Nat,h=0 ∨ (long=some v.val ∧ h=1)→h<(g.toFun (names v.val)).length)
 (window:∀v:Fin 3,∀j∈[whereFirst o v.val,whereLast o v.val],∀h:Nat,h=0 ∨ (long=some v.val ∧ h=1)→shift j+h≤2)
 (liftC:∀j:Fin 6,∀h≤2,F ((splice u (z.take j.val)).length+h)=w.testBit (b.getD j.val 0+h)):
 bitsOK w (edges o b shift long)=false:=by
 apply PatternEdgeBankIncompatibility.no_disagreement
 intro v hv h hh
 let c:Fin 3:=⟨v,hv⟩
 have M:=mark_names o ok c
 have L:h<(g.toFun (names v)).length:=available c h hh
 have rd (j:Nat)(small:j<6)(val:o.getD j 3=v)(loc:j∈[whereFirst o v,whereLast o v]):
    w.testBit (b.getD j 0+shift j+h)=(g.toFun (names v))[h]:=by
   let s:Fin 6:=⟨j,small⟩
   let p:Fin z.length:=⟨j,by omega⟩
   have name:z[p].1=names v:=names_at z o names ids p v val
   have lp:h<(g.toFun z[p].1).length:=name ▸ L
   have read:=source_read g u z p h lp F obs
   change F ((splice u (z.take j)).length+scalar (debt g) (splice u (z.take j))+h)=(g.toFun z[p].1)[h] at read
   rw [matchShift s, Nat.add_assoc, liftC s (shift j+h) (window c j loc h hh)] at read
   simpa only [name,Nat.add_assoc] using read
 exact (rd _ M.1 M.2.2.1 (by simp [c])).trans (rd _ M.2.1 M.2.2.2 (by simp [c])).symm
end PatternPhysicalEdgeContradiction
