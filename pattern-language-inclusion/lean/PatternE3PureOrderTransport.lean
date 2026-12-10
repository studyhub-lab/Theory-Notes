import PatternE3PureMatchingOrders
import PatternE3PureSaturatedEdges
namespace E3PureOrders
open PatlangInclusionDepth E3GapWeave E3PureRuns E3OriginalRuns E3CanonicalTransport E3FourCopies
def permName(p:List Nat)(i:Nat):Nat:=if i<3 then decode p i else i
theorem pinverses(p:List Nat)(hp:p∈perms):∃q∈perms,∀i:Fin 3,permName q (permName p i.val)=i.val:=by
 simp only [perms,List.mem_cons,List.not_mem_nil,or_false] at hp
 rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;>
 first | exact ⟨[0,1,2],by decide,by decide⟩ | exact ⟨[0,2,1],by decide,by decide⟩ | exact ⟨[1,0,2],by decide,by decide⟩ | exact ⟨[1,2,0],by decide,by decide⟩ | exact ⟨[2,0,1],by decide,by decide⟩ | exact ⟨[2,1,0],by decide,by decide⟩
theorem fixed_blocks(p mid:List Nat):(blocks 3 mid).map (List.map (permName p))=blocks 3 mid:=by
 conv_rhs => rw [←List.map_id (blocks 3 mid)]
 apply List.map_congr_left
 intro u hu
 change u.map (permName p)=u
 conv_rhs => rw [←List.map_id u]
 apply List.map_congr_left
 intro j hj
 have k:j∈(blocks 3 mid).flatten:=List.mem_flatten.mpr ⟨u,hu,hj⟩
 rw [block_flat] at k
 have g:3≤j:=(List.mem_range'_1.mp k).1
 simp [permName,Nat.not_lt.mpr g]
theorem saturated_rename(p w mid:List Nat)(bw:∀j∈w,j<3):
 ren (permName p) (saturated 3 w mid)=saturated 3 (w.map (decode p)) mid:=by
 have E:w.map (permName p)=w.map (decode p):=by
  apply List.map_congr_left;intro j hj;simp [permName,bw j hj]
 have s:ren (permName p) (populated 3 w mid)=populated 3 (w.map (decode p)) mid:=by
  simp only [populated,ren_weave,ren_sy_nat,fixed_blocks,E]
 have a:=congrArg (fun q:List E3GapWeave.S=>L 2 (R 2 q)) s
 simpa [saturated,L,R,ren,List.map_append,renSym,permName] using a
theorem original_permutation(p w mid:List Nat)(hp:p∈perms)(bw:∀j∈w,j<3):
 E3AllLengths.bound (saturated 3 (w.map (decode p)) mid) ↔ E3AllLengths.bound (saturated 3 w mid):=by
 obtain ⟨q,_,inv⟩:=pinverses p hp
 have z:=transport (saturated 3 w mid) (permName p) (permName q) (by
  intro x _
  by_cases h:x<3
  · exact inv ⟨x,h⟩
  · simp [permName,h])
 rwa [saturated_rename _ _ _ bw] at z
end E3PureOrders