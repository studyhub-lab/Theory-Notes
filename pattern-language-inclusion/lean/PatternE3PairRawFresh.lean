import PatternE3MarkedParse
import PatternE3LiteralFamilies
namespace E3PairRaw
open PatlangInclusionDepth E3OriginalRuns E3CanonicalTransport E3UncappedFour
def survivors (x y:Nat)(s:List Nat):List Nat:=(s.filter (· != x)).filter (· != y)
theorem fresh_two (q:List (PatlangInclusionDepth.Sym Bool))(x y:Nat)(xy:x≠y)
 (he:excess q=3)(len:q.length=(names q).length+1)(cx:q.count (.var x)=2)(cy:q.count (.var y)=2):
 (x::y::survivors x y (names q)).Nodup:=by
 let s:=names q
 let r:=s.filter (· !=x)
 let u:=r.filter (· !=y)
 have hc:s.count x=2:=(name_count q x).trans cx
 have hd:s.count y=2:=(name_count q y).trans cy
 have hd':r.count y=2:=by simpa [r,List.count_filter,xy.symm] using hd
 have fx:=E3RawCountFour.eraseFacts x s
 have fy:=E3RawCountFour.eraseFacts y r
 have NX:x∉patVars (sy r):=by simp [mem_sy,r]
 have NY:y∉patVars (sy u):=by simp [mem_sy,u]
 have X:x∈patVars (sy s):=(mem_sy _ _).mpr (List.count_pos_iff.mp (by omega))
 have Y:y∈patVars (sy r):=(mem_sy _ _).mpr (List.count_pos_iff.mp (by omega))
 have xcard:=congrArg Finset.card fx.2
 have ycard:=congrArg Finset.card fy.2
 change (insert x (patVars (sy r))).card=(insert x (patVars (sy s))).card at xcard
 change (insert y (patVars (sy u))).card=(insert y (patVars (sy r))).card at ycard
 rw [Finset.card_insert_of_notMem NX,Finset.insert_eq_of_mem X] at xcard
 rw [Finset.card_insert_of_notMem NY,Finset.insert_eq_of_mem Y] at ycard
 have D:patVars (sy s)=patVars q:=name_vars q
 have lx:r.length+s.count x=s.length:=fx.1
 have ly:u.length+r.count y=r.length:=fy.1
 have E:q.length=s.length+1:=len
 unfold excess at he
 have eq:(patVars (sy u)).card=u.length:=by rw [D] at xcard;omega
 have nd:=E3RawCountFour.zero_nodup u eq
 have NXX:x∉u:=by simp [u,r]
 have NYY:y∉u:=by simp [u]
 exact List.nodup_cons.mpr ⟨by simpa [xy] using NXX,List.nodup_cons.mpr ⟨NYY,nd⟩⟩
end E3PairRaw
