import PatternE3TwoPairTagModel
import PatternE3PairRawFresh
import PatternE3PairSignatureLift
namespace E3PairRaw
open PatlangInclusionDepth E3CanonicalTransport E3GapWeave E3OriginalRuns E3TwoPairFinite E3PairCapped E3PairParse
/-- On the unrestricted input list, count hypotheses alone supply the marked order, unique
fresh gaps for the named labels, and the ability to swap the names of the doubled symbols. -/
theorem raw_decomposition (q:List S)(x y:Nat)(xy:x≠y)(ex:excess q=3)
 (one:q.length=(names q).length+1)(cx:q.count (.var x)=2)(cy:q.count (.var y)=2):
 ∃(X Y:Nat)(p:Fin 5)(m:Fin 3)(b:Bool)(u i j k l v:List Nat),
  ((X=x ∧ Y=y) ∨ (X=y ∧ Y=x)) ∧
  q=around (rawCore X Y b p m) [u,i,j,k,l,v] ∧
  (X::Y::([u,i,j,k,l,v]:List (List Nat)).flatten).Nodup:=by
 obtain ⟨u,s,hscan⟩:∃u s,scan x y q=(u,s):=⟨_,_,Prod.eta _ |>.symm⟩
 have h:=specifications x y xy q
 simp only [hscan] at h
 obtain ⟨out,un,ca,cb,len⟩:=h
 have klen:(tags s).length=5:=by omega
 obtain ⟨sw,b,p,m,hks⟩:=identify (tags s) klen (ca.trans cx) (cb.trans cy)
 have hlen:(E3PairParse.gaps s).length=5:=by simpa [E3PairParse.gaps,tags] using klen
 obtain ⟨i,j,k,l,v,hg⟩:∃i j k l v,E3PairParse.gaps s=[i,j,k,l,v]:=by
   generalize eq:E3PairParse.gaps s=ds at hlen ⊢
   cases ds with | nil=>simp at hlen | cons a ds=>
    cases ds with | nil=>simp at hlen | cons b ds=>
     cases ds with | nil=>simp at hlen | cons c ds=>
      cases ds with | nil=>simp at hlen | cons d ds=>
       cases ds with | nil=>simp at hlen | cons e ds=>cases ds <;> simp_all
 let X:=if sw then y else x
 let Y:=if sw then x else y
 refine ⟨X,Y,p,m,b,u,i,j,k,l,v,by cases sw <;> simp [X,Y],?_,?_⟩
 · calc q = sy u++emit x y s:=out.symm
        _ = around ((tags s).map (tok x y)) (u::E3PairParse.gaps s):=by rw [around,spell]
        _ = around (rawCore X Y b p m) [u,i,j,k,l,v]:=by rw [hks,model_source,hg]
 · have F:=fresh_two q x y xy ex one cx cy
   change (x::y::retained x y (names q)).Nodup at F
   rw [←un,hg] at F
   have G:(x::y::([u,i,j,k,l,v]:List (List Nat)).flatten).Nodup:=by simpa using F
   cases sw
   · exact G
   · exact (List.Perm.swap x y _).nodup_iff.mpr G
theorem original_of_saturated
 (H:∀p m g,E3AllLengths.bound (source p m g))
 (q:List S)(x y:Nat)(xy:x≠y)(ex:excess q=3)(one:q.length=(names q).length+1)
 (cx:q.count (.var x)=2)(cy:q.count (.var y)=2):E3AllLengths.bound q:=by
 obtain ⟨X,Y,p,m,b,u,i,j,k,l,v,_,rfl,nd⟩:=raw_decomposition q x y xy ex one cx cy
 exact raw_one_signature p m b X Y u i j k l v nd (H _ _ _)
end E3PairRaw
