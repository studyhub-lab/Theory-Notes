import PatternE3PairSignatureLift
import PatternE3PureOriginalRunParser
import PatternE3GapWeaveTrim
namespace E3PureRuns
open PatlangInclusionDepth E3GapWeave E3OriginalRuns E3CanonicalTransport
def blocks(start:Nat):List Nat→List (List Nat)
 | []=>[]
 | n::ns=>List.range' start n :: blocks (start+n) ns
theorem block_lengths(start:Nat)(ns:List Nat):(blocks start ns).map List.length=ns:=by
 induction ns generalizing start with
 | nil=>rfl
 | cons n ns ih=>simp [blocks,ih]
theorem block_flat(start:Nat)(ns:List Nat):(blocks start ns).flatten=List.range' start ns.sum:=by
 induction ns generalizing start with
 | nil=>rfl
 | cons n ns ih=>simp [blocks,ih,List.range'_append_1]
theorem canonical_fresh(r:Nat)(ns:List Nat):((List.range r)++(blocks r ns).flatten).Nodup:=by
 have w:=List.range'_append_1 (s:=0) (m:=r) (n:=ns.sum)
 simp only [Nat.zero_add] at w
 rw [block_flat,List.range_eq_range',w,←List.range_eq_range'];exact List.nodup_range
def canonical (r:Nat)(order ls:List Nat):List E3GapWeave.S:=around (sy order) (blocks r ls)
theorem ren_sy_nat (f:Nat→Nat)(s:List Nat):ren f (sy s)=sy (s.map f):=E3GapWeave.map_sy f s
/-- Normalization of *one* concrete singleton profile for any number of marked variables.
The canonical term uses actual original-language symbols, not a coded membership predicate. -/
theorem original_to_profile(xs ms:List Nat)(ss:List (List Nat))
 (hms:∀j∈ms,j∈xs)(ls:ss.length=ms.length+1)(nd:(xs++ss.flatten).Nodup):
 E3AllLengths.bound (around (sy ms) ss) ↔
 E3AllLengths.bound (canonical xs.length (ms.map xs.idxOf) (ss.map fun u=>min 2 u.length)):=by
 let ns:=ss.map (fun u=>min 2 u.length)
 let ts:=ss.map (List.take 2)
 let is:=ms.map xs.idxOf
 have T:∀i∈patVars (sy is),i<xs.length:=by
   intro i hi;have K: i∈is:=(mem_sy _ _).mp hi
   obtain ⟨j,hj,rfl⟩:=List.mem_map.mp K
   exact List.idxOf_lt_length_iff.mpr (hms _ hj)
 have O:ren (decode xs) (sy is)=sy ms:=by
   rw [ren_sy_nat];apply congrArg sy
   change (ms.map xs.idxOf).map (decode xs)=ms
   rw [List.map_map];conv_rhs => rw [←List.map_id ms]
   apply List.map_congr_left
   intro j hj;simpa [decode,Function.comp_def,List.getElem?_idxOf (hms j hj)]
 have Z:ren (decode (List.range xs.length)) (sy is)=sy is:=by
   rw [ren_sy_nat];apply congrArg sy;conv_rhs => rw [←List.map_id is]
   apply List.map_congr_left
   intro i hi;have b:=T i ((mem_sy _ _).mpr hi)
   simp [decode,List.getElem?_eq_getElem (by simpa using b : i<(List.range xs.length).length)]
 have len:ts.map List.length=ns:=by simp [ts,ns,List.map_map,Function.comp_def]
 have C:ts.flatten.Sublist ss.flatten:=E3PairCapped.take_flat ss
 have ct:(xs++ts.flatten).Nodup:=nd.sublist ((List.Sublist.refl xs).append C)
 have d:=same_gap_profile (sy is) xs (List.range xs.length) ts (blocks xs.length ns) T (by simp) ct (canonical_fresh _ _) (by rw [len,block_lengths])
 rw [O,Z] at d
 have free:=List.nodup_append.mp nd
 have sep:∀j∈ss.flatten,j∉patVars (sy ms):=by
   intro j m a;exact free.2.2 j (hms j ((mem_sy _ _).mp a)) j m rfl
 exact (trim (sy ms) ss (by simpa [sy] using ls) free.2.1 sep).trans d
end E3PureRuns