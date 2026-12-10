import PatternE3TwoPairContiguousCore
namespace E3TwoPairFinite
open PatlangInclusionDepth E3CanonicalTransport E3FourCopies E3OriginalRuns
theorem exterior_raw_short (x y:Nat)(b:Bool)(p:Fin 5)(m:Fin 3)(u v:List Nat)
    (nd:(x::y::(u++v)).Nodup)(su:u.length≤2)(sv:v.length≤2):
    E3AllLengths.bound (sy u++rawCore x y b p m++sy v):=by
  let a:Fin 3:=⟨u.length,by omega⟩
  let z:Fin 3:=⟨v.length,by omega⟩
  have La:(leftNames a).length=a.val:=(show ∀k : Fin 3, (leftNames k).length=k.val by decide) a
  have Rz:(rightNames z).length=z.val:=(show ∀k : Fin 3, (rightNames k).length=k.val by decide) z
  have lu:(leftNames a).length=u.length:=La
  have lv:(rightNames z).length=v.length:=Rz
  have nc:(0::1::(leftNames a++rightNames z)).Nodup:=(show ∀a z : Fin 3, (0::1::(leftNames a++rightNames z)).Nodup by decide) a z
  have ll:(0::1::(leftNames a++rightNames z)).length=(x::y::(u++v)).length:=by simp [lu,lv]
  obtain ⟨f,g,table,inv⟩:=E3GapTransport.rename _ _ nc nd ll
  simp only [List.map_cons,List.cons.injEq,List.map_append] at table
  obtain ⟨f0,f1,t⟩:=table
  obtain ⟨fl,fr⟩:=List.append_inj t (by simpa using lu)
  have vars:∀i∈patVars (signed b p m),i=0 ∨ i=1:=by cases b <;> fin_cases p <;> fin_cases m <;> decide
  have mid:ren f (signed b p m)=rawCore x y b p m:=by
    apply List.map_congr_left
    intro s hs
    cases s with
    | const=>rfl
    | var i=>
      rcases vars i ((var_mem _ _).mp hs) with rfl|rfl <;> simp [renSym,rep,f0,f1]
  have rsy:∀(l t:List Nat),l.map f=t → ren f (sy l)=sy t:=by
    intro l t e
    simpa [ren,sy,renSym,List.map_map,Function.comp_def] using congrArg (List.map (Sym.var (α:=Bool))) e
  let C:=sy (leftNames a)++signed b p m++sy (rightNames z)
  have inverse:∀i∈patVars C,g (f i)=i:=by
    intro i h;apply inv i
    simp only [C,patVars_append,Finset.mem_union,mem_sy] at h
    rcases h with ((l|t)|r)
    · simp [l]
    · rcases vars i t with rfl|rfl <;> simp
    · simp [r]
  have cr:E3AllLengths.bound C:=by simpa [C,spelling] using arbitraryEnds p m b a z
  have target:ren f C=sy u++rawCore x y b p m++sy v:=by
    change ((sy (leftNames a)++signed b p m++sy (rightNames z)).map (renSym f))=_
    simp only [List.map_append]
    change ren f (sy (leftNames a))++ren f (signed b p m)++ren f (sy (rightNames z))=_
    rw [rsy _ _ fl,mid,rsy _ _ fr]
  rw [←target]
  exact (transport C _ _ inverse).2 cr
theorem exterior_raw (x y:Nat)(b:Bool)(p:Fin 5)(m:Fin 3)(u v:List Nat)
    (nd:(x::y::(u++v)).Nodup):
    E3AllLengths.bound (sy u++rawCore x y b p m++sy v):=by
  let core:=rawCore x y b p m
  obtain ⟨nx,nm⟩:=List.nodup_cons.mp nd
  obtain ⟨ny,uv⟩:=List.nodup_cons.mp nm
  obtain ⟨nu,nv,dis⟩:=List.nodup_append.mp uv
  have sep:∀j∈u++v,j∉patVars core:=by
    intro j h h';rcases core_subset x y b p m j h' with rfl|rfl
    · exact nx (List.mem_cons_of_mem y h)
    · exact ny h
  have front:=clip [] (core++sy v) u nu (by
    intro j h;have J:=sep j (List.mem_append_left _ h)
    have V:j∉v:=fun m=>dis j h j m rfl
    simp [patVars_append,mem_sy,J,V,patVars])
  have back:=clip (sy (u.take 2)++core) [] v nv (by
    intro j h;have J:=sep j (List.mem_append_right _ h)
    have U:j∉u.take 2:=fun m=>dis j ((List.take_sublist 2 u).subset m) j h rfl
    simp [patVars_append,mem_sy,J,U,patVars])
  have sub:(x::y::(u.take 2++v.take 2)).Sublist (x::y::(u++v)):=
    .cons₂ _ (.cons₂ _ ((List.take_sublist 2 u).append (List.take_sublist 2 v)))
  have fn:=exterior_raw_short x y b p m (u.take 2) (v.take 2) (nd.sublist sub) (by simp) (by simp)
  apply (show E3AllLengths.bound (sy u++core++sy v) ↔ E3AllLengths.bound (sy (u.take 2)++core++sy v) by simpa [List.append_assoc] using front).2
  exact (show E3AllLengths.bound (sy (u.take 2)++core++sy v) ↔ E3AllLengths.bound (sy (u.take 2)++core++sy (v.take 2)) by simpa using back).2 fn
end E3TwoPairFinite