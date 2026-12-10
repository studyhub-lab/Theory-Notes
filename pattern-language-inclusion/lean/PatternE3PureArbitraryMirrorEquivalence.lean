import PatternE3PureMirrorShells
namespace E3PureReverse
open PatlangInclusionDepth E3GapWeave E3PureRuns E3OriginalRuns E3CanonicalTransport E3FourCopies E3TwoPairFinite
/-- Any number of repeated positions with any names below r, no order or multiplicity assumption.
The fresh interior gaps can have arbitrary lengths as long as all fresh labels stay below the
reserved exterior labels. In particular this is not a finite table or a three-pair axiom. -/
theorem raw_mirror(r:Nat)(w mid:List Nat)(h:w.length=mid.length+1)(bw:∀i∈w,i<r)(room:r+mid.sum≤100):
 E3AllLengths.bound (saturated r w.reverse mid.reverse) → E3AllLengths.bound (saturated r w mid):=by
 let u:=leftNames 2;let v:=rightNames 2;let base:=blocks r mid;let next:=blocks r mid.reverse
 have orig:(List.range r++(envelop u base v).flatten).Nodup:=edge_nodup r mid 2 2 room
 have fa:(List.range r++(envelop v.reverse (base.reverse.map List.reverse) u.reverse).flatten).Nodup:=by
   rw [←shell_listrev];exact mixed_rev _ _ orig
 have fb:(List.range r++(envelop u next v).flatten).Nodup:=by
   apply edge_nodup;simpa using room
 have blen:(base.reverse.map List.reverse).map List.length=mid.reverse:=by
   have x:=congrArg List.reverse (block_lengths r mid)
   simpa [base,List.map_map,List.map_reverse,Function.comp_def] using x
 have lens:(envelop v.reverse (base.reverse.map List.reverse) u.reverse).map List.length=(envelop u next v).map List.length:=by
   simp only [envelop,List.map_cons,List.map_append,List.map_nil,List.length_reverse,blen]
   rw [show next.map List.length=mid.reverse from block_lengths r mid.reverse]
   rfl
 have h':w.reverse.length=mid.reverse.length+1:=by simpa using h
 have m:∀j∈w.reverse,j<r:=by simpa using bw
 have zz:=equal_shells r w.reverse _ _ m fa fb lens
 have e:(sy w).reverse=sy w.reverse:=by simp [sy]
 intro H
 apply E3SourceReversal.transfer
 rw [side_eq r w mid h,shell_reversed _ _ _ _ (shape_len r w mid h),e]
 apply zz.mpr
 rwa [←side_eq r w.reverse mid.reverse h']
theorem iff_raw_mirror(r:Nat)(w mid:List Nat)(h:w.length=mid.length+1)(bw:∀i∈w,i<r)(room:r+mid.sum≤100):
 E3AllLengths.bound (saturated r w.reverse mid.reverse) ↔ E3AllLengths.bound (saturated r w mid):=by
 refine ⟨raw_mirror r w mid h bw room,?_⟩
 simpa using raw_mirror r w.reverse mid.reverse (by simpa using h) (by simpa using bw) (by simpa using room)
end E3PureReverse