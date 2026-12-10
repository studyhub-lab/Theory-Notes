import PatternE3PureSaturatedEdges
import PatternE3SourceReversal
namespace E3PureReverse
open PatlangInclusionDepth E3GapWeave E3PureRuns E3OriginalRuns E3CanonicalTransport
theorem snoc_weave(ks:List S)(ss:List (List Nat))(x:S)(u:List Nat)(h:ks.length=ss.length+1):
 weave (ks++[x]) (ss++[u])=weave ks ss++sy u++[x]:=by
 induction ks generalizing ss with
 | nil=>simp at h
 | cons a ks ih=>cases ss with
   | nil=>have e:ks=[]:=List.length_eq_zero_iff.mp (by simpa using h)
          simp [e,weave]
   | cons z zs=>
      have l:ks.length=zs.length+1:=by simpa using h
      simp [weave,ih zs l,List.append_assoc]
theorem weave_reverse(ks:List S)(ss:List (List Nat))(h:ks.length=ss.length+1):
 (weave ks ss).reverse=weave ks.reverse (ss.reverse.map List.reverse):=by
 induction ks generalizing ss with
 | nil=>simp at h
 | cons a ks ih=>cases ss with
   | nil=>have e:ks=[]:=List.length_eq_zero_iff.mp (by simpa using h)
          simp [e,weave]
   | cons z zs=>
      have l:ks.length=zs.length+1:=by simpa using h
      have v:ks.reverse.length=(zs.reverse.map List.reverse).length+1:=by simpa using l
      simp only [weave,List.reverse_cons,List.reverse_append,List.map_append,List.map_cons,List.map_nil]
      rw [ih zs l,snoc_weave _ _ _ _ v]
      simp [sy,List.map_reverse,List.append_assoc]
theorem flat_rev(ss:List (List Nat)):(ss.reverse.map List.reverse).flatten=ss.flatten.reverse:=by
 induction ss with
 | nil=>rfl
 | cons s ss ih=>simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.reverse_append,ih]
theorem mixed_rev(r:Nat)(ss:List (List Nat))(nd:((List.range r)++ss.flatten).Nodup):
 ((List.range r)++(ss.reverse.map List.reverse).flatten).Nodup:=by
 rw [flat_rev];rcases List.nodup_append.mp nd with ⟨a,b,d⟩
 exact List.nodup_append.mpr ⟨a,by simpa using b,by simpa using d⟩
end E3PureReverse