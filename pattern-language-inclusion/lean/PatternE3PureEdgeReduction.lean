import PatternE3PureSaturatedEdges
namespace E3PureRuns
open PatlangInclusionDepth E3GapWeave E3CanonicalTransport E3OriginalRuns E3TwoPairFinite
theorem idx_range (r i:Nat)(h:i<r):(List.range r).idxOf i=i:=by
 have m:=List.mem_range.mpr h
 have v:=List.getElem?_idxOf m
 have l:=List.idxOf_lt_length_iff.mpr m
 rw [List.getElem?_eq_getElem l] at v
 simpa only [List.getElem_range, Option.some.injEq] using v
theorem bounded_digits (mid:List Nat)(small:∀i∈mid,i≤2):mid.map (min 2)=mid:=by
 conv_rhs => rw [←List.map_id mid]
 apply List.map_congr_left
 intro i hi;exact Nat.min_eq_right (small _ hi)
theorem from_saturated (r:Nat)(w mid:List Nat)(a z:Fin 3)(wlen:w.length=mid.length+1)
 (H:∀j∈w,j<r)(small:∀i∈mid,i≤2)(room:r+mid.sum≤100)
 (B:E3AllLengths.bound (saturated r w mid)):
 E3AllLengths.bound (canonical r w (a.val::(mid++[z.val]))):=by
 let u:=leftNames a
 let v:=rightNames z
 let bs:=blocks r mid
 let ss:=u::(bs++[v])
 have bl:bs.length=mid.length:=by simpa [bs] using congrArg List.length (block_lengths r mid)
 have lss:ss.length=w.length+1:=by simp [ss,wlen,bl]
 have ur:u.length=a.val:=(show ∀i:Fin 3,(leftNames i).length=i.val by decide) a
 have vr:v.length=z.val:=(show ∀i:Fin 3,(rightNames i).length=i.val by decide) z
 have B0:=edge_terms (populated r w mid) (by intro j m;exact lt_of_lt_of_le (support_bound _ _ _ H j m) room) a z B
 have body:E3AllLengths.bound (around (sy w) ss):=by
   change E3AllLengths.bound (sy u++weave (sy w) (bs++[v]))
   rw [E3PairCapped.append_last _ _ _ (by simp [sy,bl,wlen])]
   simpa [populated,u,v,bs,List.append_assoc] using B0
 have p:=original_to_profile (List.range r) w ss (by intro i hi;exact List.mem_range.mpr (H i hi)) lss (edge_nodup _ _ _ _ room)
 have ww:w.map (List.range r).idxOf=w:=by
   conv_rhs => rw [←List.map_id w]
   apply List.map_congr_left;intro i hi;exact idx_range _ _ (H _ hi)
 have m:bs.map (fun d=>min 2 d.length)=mid:=by
   have b:=congrArg (List.map (min 2)) (block_lengths r mid)
   simpa [bs,List.map_map,Function.comp_def,bounded_digits mid small] using b
 have caps:ss.map (fun u=>min 2 u.length)=a.val::(mid++[z.val]):=by
   simp [ss,m,ur,vr,Nat.min_eq_right (show a.val≤2 by omega),Nat.min_eq_right (show z.val≤2 by omega)]
 have b:=p.mp body
 simpa only [List.length_range,ww,caps] using b
end E3PureRuns