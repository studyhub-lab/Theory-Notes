import PatternE3PureFiniteGapReference
import PatternE3PairCappedWindow
namespace E3PureRuns
open PatlangInclusionDepth E3OriginalRuns E3GapWeave E3TwoPairFinite E3FourCopies E3CanonicalTransport
def populated(r:Nat)(order mid:List Nat):List (E3GapWeave.S):=weave (sy order) (blocks r mid)
def saturated (r:Nat)(order mid:List Nat):List (E3GapWeave.S):=L 2 (R 2 (populated r order mid))
theorem support_bound(r:Nat)(order mid:List Nat)(H:∀j∈order,j<r):
 ∀j∈patVars (populated r order mid),j<r+mid.sum:=by
 intro j h;rcases mem_weave _ _ h with a|a
 · have hp:=H j ((mem_sy _ _).mp a);omega
 · rw [block_flat] at a;exact (List.mem_range'_1.mp a).2
theorem edge_terms (q:List E3GapWeave.S)(small:∀j∈patVars q,j<100)(a z:Fin 3)
 (h:E3AllLengths.bound (L 2 (R 2 q))):E3AllLengths.bound (sy (leftNames a)++q++sy (rightNames z)):=by
 have g:∀k,100≤k→k∉patVars q:=by intro k K hk;have b:=small k hk;omega
 have rr:E3AllLengths.bound (R z (L 2 q)):=by
   apply peelR
   · simp [L,patVars,g 102 (by decide)]
   · simp [L,patVars,g 103 (by decide)]
   · simpa [L,R] using h
 have out:E3AllLengths.bound (L a (R z q)):=by
   apply peelL
   · fin_cases z <;> simp [R,patVars_append,patVars,g 100 (by decide)]
   · fin_cases z <;> simp [R,patVars_append,patVars,g 101 (by decide)]
   · fin_cases z <;> exact rr
 fin_cases a <;> fin_cases z <;> simpa [L,R,sy,leftNames,rightNames,List.append_assoc] using out
theorem edge_nodup(r:Nat)(mid:List Nat)(a z:Fin 3)(small:r+mid.sum≤100):
 ((List.range r)++(leftNames a::(blocks r mid++[rightNames z])).flatten).Nodup:=by
 have hU:∀i∈(List.range r++(blocks r mid).flatten),∀j∈(leftNames a++rightNames z),i≠j:=by
   intro i hi j hj eq;subst j
   have lt:i<100:=by
     rcases List.mem_append.mp hi with h|h
     · have b:=List.mem_range.mp h;omega
     · rw [block_flat] at h;have b:=(List.mem_range'_1.mp h).2;omega
   fin_cases a <;> fin_cases z <;> simp [leftNames,rightNames] at hj <;> omega
 have nd:(List.range r++(blocks r mid).flatten++(leftNames a++rightNames z)).Nodup:=by
   apply List.nodup_append.mpr;exact ⟨canonical_fresh r mid,by fin_cases a <;> fin_cases z <;> decide,hU⟩
 have pm:List.Perm ((List.range r)++((blocks r mid).flatten++(leftNames a++rightNames z))) ((List.range r)++(leftNames a++((blocks r mid).flatten++rightNames z))):=
   (List.perm_append_comm_assoc _ _ _).append_left _
 simpa [List.append_assoc] using pm.nodup_iff.mp (by simpa [List.append_assoc] using nd)
end E3PureRuns