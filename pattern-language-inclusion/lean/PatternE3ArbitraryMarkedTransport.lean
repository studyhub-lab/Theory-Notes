import PatternE3GapWeaveTrim
namespace E3GapWeave
open PatlangInclusionDepth E3CanonicalTransport E3OriginalRuns
def decode (xs:List Nat)(i:Nat):Nat:=(xs[i]?).getD 0
theorem decoded_mem(xs:List Nat)(i:Nat)(hi:i<xs.length):decode xs i ∈xs:=by
 simpa [decode,List.getElem?_eq_getElem hi] using List.getElem_mem (l:=xs) hi
theorem map_decode(xs:List Nat)(f:Nat→Nat)(i:Nat)(hi:i<xs.length):
 decode (xs.map f) i=f (decode xs i):=by simp [decode,List.getElem?_map,List.getElem?_eq_getElem hi]
/-- Every bounded abstract marked word (any number of repeated symbols, and constants permitted)
gives the same original affine-height result under arbitrary bijections of the marked names and
a separate positional bijection across all fresh singleton gaps. -/
theorem same_gap_profile (ks:List S)(xs ys:List Nat)(ss ts:List (List Nat))
 (mark:∀i∈patVars ks,i<xs.length)(lxy:xs.length=ys.length)
 (cs:(xs++ss.flatten).Nodup)(ct:(ys++ts.flatten).Nodup)
 (lens:ss.map List.length=ts.map List.length):
 E3AllLengths.bound (around (ren (decode xs) ks) ss) ↔ E3AllLengths.bound (around (ren (decode ys) ks) ts):=by
 have lf:ss.flatten.length=ts.flatten.length:=by simpa only [List.length_flatten] using congrArg List.sum lens
 obtain ⟨f,g,w,iv⟩:=E3GapTransport.rename _ _ cs ct (by simp [lxy,lf])
 rw [List.map_append] at w
 obtain ⟨mn,ms⟩:=List.append_inj w (by simpa using lxy)
 have M:=E3GapTransport.split_map f _ _ lens ms
 have T:ren f (ren (decode xs) ks)=ren (decode ys) ks:=by
   simp only [ren,List.map_map]
   apply List.map_congr_left
   intro a ha
   cases a with
   | const b=>rfl
   | var i=>
     have hi:=mark i ((var_mem ks i).mp ha)
     have z:=map_decode xs f i hi
     rw [mn] at z
     change PatlangInclusionDepth.Sym.var (f (decode xs i))=.var (decode ys i)
     exact congrArg PatlangInclusionDepth.Sym.var z.symm
 have I:∀i∈patVars (around (ren (decode xs) ks) ss),g (f i)=i:=by
   intro i hi;apply iv
   rcases mem_around _ _ hi with hit|hit
   · rw [vars_ren] at hit
     obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hit
     exact List.mem_append_left _ (decoded_mem xs j (mark j hj))
   · exact List.mem_append_right _ hit
 have tr:=transport (around (ren (decode xs) ks) ss) f g I
 rw [ren_around,T,M] at tr;exact tr.symm
end E3GapWeave