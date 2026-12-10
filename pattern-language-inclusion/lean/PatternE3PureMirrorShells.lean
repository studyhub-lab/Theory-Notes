import PatternE3PureReversalWeave
namespace E3PureReverse
open PatlangInclusionDepth E3GapWeave E3PureRuns E3OriginalRuns E3CanonicalTransport E3FourCopies E3TwoPairFinite
def envelop(u:List Nat)(ss:List (List Nat))(v:List Nat):List (List Nat):=u::(ss++[v])
theorem shell(ks:List S)(ss:List (List Nat))(u v:List Nat)(h:ks.length=ss.length+1):
 around ks (envelop u ss v)=sy u++weave ks ss++sy v:=by
 change sy u++weave ks (ss++[v])=_
 rw [E3PairCapped.append_last _ _ _ h,List.append_assoc]
theorem shell_reversed(ks:List S)(ss:List (List Nat))(u v:List Nat)(h:ks.length=ss.length+1):
 (around ks (envelop u ss v)).reverse=around ks.reverse (envelop v.reverse (ss.reverse.map List.reverse) u.reverse):=by
 have hv:ks.reverse.length=(ss.reverse.map List.reverse).length+1:=by simpa using h
 rw [shell _ _ _ _ h,shell _ _ _ _ hv]
 simp [List.reverse_append,weave_reverse _ _ h,sy,List.map_reverse,List.append_assoc]
theorem shell_listrev(ss:List (List Nat))(u v:List Nat):
 (envelop u ss v).reverse.map List.reverse=envelop v.reverse (ss.reverse.map List.reverse) u.reverse:=by
 simp [envelop,List.reverse_cons,List.reverse_append,List.append_assoc]
theorem shape_len (r:Nat)(w mid:List Nat)(h:w.length=mid.length+1):
 (sy w).length=(blocks r mid).length+1:=by
 have l:(blocks r mid).length=mid.length:=by simpa using congrArg List.length (block_lengths r mid)
 simpa [sy,l] using h
theorem side_eq(r:Nat)(w mid:List Nat)(h:w.length=mid.length+1):
 saturated r w mid=around (sy w) (envelop (leftNames 2) (blocks r mid) (rightNames 2)):=by
 rw [shell _ _ _ _ (shape_len r w mid h)]
 simp [saturated,populated,L,R,leftNames,rightNames,sy,List.append_assoc]
theorem ren_range(r:Nat)(w:List Nat)(bw:∀j∈w,j<r):
 ren (decode (List.range r)) (sy w)=sy w:=by
 rw [map_sy];apply congrArg sy
 conv_rhs => rw [←List.map_id w]
 apply List.map_congr_left;intro j hj;simp [decode,List.getElem?_range (bw j hj)]
theorem equal_shells(r:Nat)(w:List Nat)(a b:List (List Nat))(bw:∀j∈w,j<r)
 (fa:(List.range r++a.flatten).Nodup)(fb:(List.range r++b.flatten).Nodup)(L:a.map List.length=b.map List.length):
 E3AllLengths.bound (around (sy w) a) ↔ E3AllLengths.bound (around (sy w) b):=by
 have mr:∀j∈patVars (sy w),j<(List.range r).length:=by
  intro j hj;simpa using bw j ((mem_sy _ _).mp hj)
 have z:=same_gap_profile (sy w) (List.range r) (List.range r) a b mr rfl fa fb L
 simpa only [ren_range r w bw] using z
end E3PureReverse