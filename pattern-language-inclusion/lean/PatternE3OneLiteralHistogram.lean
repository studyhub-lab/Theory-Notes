import PatternE3PairRawFresh
namespace E3PairRaw
open E3UncappedFour PatlangInclusionDepth E3OriginalRuns E3CanonicalTransport
theorem card_sy (s:List Nat):(patVars (sy s)).card=s.toFinset.card:=by
 have e:patVars (sy s)=s.toFinset:=by ext z;simp [mem_sy]
 rw [e]
theorem surplus_repeat (s:List Nat)(h:(patVars (sy s)).card<s.length):∃x,2≤s.count x:=by
 by_contra! N
 have nd:s.Nodup:=List.nodup_iff_count_eq_one.mpr (by
   intro a ma
   have p:=List.count_pos_iff.mpr ma
   have k:=N a
   omega)
 have c:=List.toFinset_card_of_nodup nd
 rw [card_sy] at h;omega
theorem diff_on_remove (s:List Nat)(x:Nat)(mx:x∈s):
 let r:=s.filter (· !=x)
 (patVars (sy r)).card+1=(patVars (sy s)).card ∧ r.length+s.count x=s.length:=by
 let r:=s.filter (· !=x)
 have F:=E3RawCountFour.eraseFacts x s
 have N:x∉patVars (sy r):=by simp [r,mem_sy]
 have M:x∈patVars (sy s):=(mem_sy _ _).mpr mx
 have z:=congrArg Finset.card F.2
 change (insert x (patVars (sy r))).card=(insert x (patVars (sy s))).card at z
 rw [Finset.card_insert_of_notMem N,Finset.insert_eq_of_mem M] at z
 exact ⟨z,F.1⟩
/-- Exactly the two possible partitions of two excess variable occurrences, derived from
the raw excess and literal count; this is not an a-priori condition on the input. -/
theorem histogram3 (q:List (PatlangInclusionDepth.Sym Bool))(h:excess q=3)
 (one:q.length=(names q).length+1):
 (∃x,q.count (.var x)=3) ∨ (∃x y,x≠y ∧ q.count (.var x)=2 ∧ q.count (.var y)=2):=by
 let s:=names q
 have W:patVars (sy s)=patVars q:=name_vars q
 have l:q.length=s.length+1:=one
 unfold excess at h
 have gap:s.length=(patVars (sy s)).card+2:=by rw [W];omega
 obtain ⟨x,c⟩:=surplus_repeat s (by omega)
 let r:=s.filter (· !=x)
 have X:x∈s:=List.count_pos_iff.mp (by omega)
 obtain ⟨ca,le⟩:=diff_on_remove s x X
 change (patVars (sy r)).card+1=(patVars (sy s)).card at ca
 change r.length+s.count x=s.length at le
 have R:(patVars (sy r)).card≤r.length:=by simpa [sy] using patVars_card_le_length (sy r)
 by_cases t:s.count x=3
 · exact Or.inl ⟨x,(name_count q x).symm.trans t⟩
 · have two:s.count x=2:=by omega
   obtain ⟨y,d⟩:=surplus_repeat r (by omega)
   have Y:y∈r:=List.count_pos_iff.mp (by omega)
   have ne:x≠y:=by rintro rfl;simpa [r] using Y
   obtain ⟨cy,ly⟩:=diff_on_remove r y Y
   have T:(patVars (sy (r.filter (· !=y)))).card≤(r.filter (· !=y)).length:=by simpa [sy] using patVars_card_le_length (sy (r.filter (· !=y)))
   have yy:r.count y=2:=by omega
   have yys:s.count y=2:=by simpa [r,List.count_filter,Ne.symm ne] using yy
   exact Or.inr ⟨x,y,ne,(name_count q x).symm.trans two,(name_count q y).symm.trans yys⟩
end E3PairRaw
