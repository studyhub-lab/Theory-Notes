import PatternE3OneLiteralDef
namespace E3MarkedRuns
open PatlangInclusionDepth E3OriginalRuns E3CanonicalTransport E3FourOccurrences
abbrev Atom:=Option Bool
abbrev Pairs:=List (Atom × List Nat)
def tok (x:Nat):Atom→Sym Bool | none=>.var x | some b=>.const b
def tail (x:Nat):Pairs→List (Sym Bool)
  | []=>[]
  | (a,u)::ps=>tok x a::sy u++tail x ps
def pool (ps:Pairs):List Nat:=ps.flatMap Prod.snd
def keys (ps:Pairs):List Atom:=ps.map Prod.fst
def sizes (ps:Pairs):List Nat:=ps.map (fun s=>s.2.length)
def cut (ps:Pairs):Pairs:=ps.map (fun (a,u)=>(a,cap u))
theorem memtail (x j:Nat)(ps:Pairs)(m:j∈patVars (tail x ps)): j=x ∨ j∈pool ps:=by
  induction ps with
  | nil=>simp [tail,patVars] at m
  | cons h tl ih=>
    obtain ⟨a,u⟩:=h
    simp [pool] at ih
    cases a <;> simp [tail,tok,patVars,patVars_append,mem_sy,pool] at m ⊢ <;> tauto
theorem clipMarked (x:Nat)(pre:List (Sym Bool))(u:List Nat)(ps:Pairs)
    (nd:(x::(u++pool ps)).Nodup)(sep:∀j∈u++pool ps,j∉patVars pre):
    E3AllLengths.bound (pre++sy u++tail x ps) ↔ E3AllLengths.bound (pre++sy (cap u)++tail x (cut ps)):=by
  obtain ⟨nx,ng⟩:=List.nodup_cons.mp nd
  obtain ⟨nu,np,dis⟩:=List.nodup_append.mp ng
  have head:=clip pre (tail x ps) u nu (by
    intro j mj;refine ⟨sep j (List.mem_append_left _ mj),?_⟩
    intro m;rcases memtail x j ps m with rfl|mt
    · exact nx (List.mem_append_left _ mj)
    · exact dis j mj j mt rfl)
  apply head.trans
  cases ps with
  | nil=>rfl
  | cons h tl=>
    obtain ⟨a,v⟩:=h
    have H:pool ((a,v)::tl)=v++pool tl:=rfl
    rw [H] at nx np dis sep
    let prefx:=pre++sy (cap u)++[tok x a]
    have recu:=clipMarked x prefx v tl (List.nodup_cons.mpr ⟨fun m=>nx (List.mem_append_right _ m),np⟩) (by
      intro j mj
      have jpre:=sep j (List.mem_append_right _ mj)
      have js:j∉cap u:=by intro H;exact dis j ((List.take_sublist 2 u).subset H) j mj rfl
      have jx:j≠x:=by rintro rfl;exact nx (List.mem_append_right _ mj)
      cases a <;> simp [prefx,patVars_append,patVars,tok,mem_sy,jpre,js,jx])
    simpa [prefx,tail,cut,List.append_assoc] using recu
termination_by ps.length

theorem alphaTail (f:Nat→Nat)(x y:Nat)(eq:f x=y)(ps ts:Pairs)
    (ke:keys ps=keys ts)(sz:sizes ps=sizes ts)(fl:(pool ps).map f=pool ts):
    ren f (tail x ps)=tail y ts:=by
  induction ps generalizing ts with
  | nil=>cases ts <;> simp_all [keys,tail,ren]
  | cons h ps ih=>
    obtain ⟨a,u⟩:=h
    cases ts with
    | nil=>simp [keys] at ke
    | cons g ts=>
      obtain ⟨b,v⟩:=g
      simp [keys] at ke
      simp [sizes] at sz
      simp only [pool,List.flatMap_cons,Prod.snd,List.map_append] at fl
      have split:=List.append_inj fl (by simpa using sz.1)
      have tr:=ih ts ke.2 sz.2 split.2
      have ru:ren f (sy u)=sy v:=by
        have e:=congrArg (List.map (Sym.var (α:=Bool))) split.1
        simpa [sy,ren,renSym,List.map_map,Function.comp_def] using e
      obtain ⟨rfl,_⟩:=ke
      have tk:renSym f (tok x a)=tok y a:=by cases a <;> simp [tok,renSym,eq]
      change renSym f (tok x a)::(sy u++tail x ps).map (renSym f)=tok y a::(sy v++tail y ts)
      rw [tk,List.map_append];exact congrArg (List.cons _) (congrArg₂ List.append ru tr)

theorem alpha (x y:Nat)(u v:List Nat)(ps ts:Pairs)
    (nx:(x::(u++pool ps)).Nodup)(ny:(y::(v++pool ts)).Nodup)
    (ke:keys ps=keys ts)(sz:sizes ps=sizes ts)(uv:u.length=v.length):
    E3AllLengths.bound (sy u++tail x ps) ↔ E3AllLengths.bound (sy v++tail y ts):=by
  have pl:(pool ps).length=(pool ts).length:=by
    have z:=congrArg List.sum sz
    simpa [pool,sizes,List.length_flatMap,List.map_map,Function.comp_def] using z
  obtain ⟨f,g,raw,iv⟩:=E3GapTransport.rename _ _ nx ny (by simp [uv,pl])
  simp only [List.map_cons,List.cons.injEq,List.map_append] at raw
  have V:=List.append_inj raw.2 (by simpa using uv)
  have rS:ren f (sy u)=sy v:=by
    simpa [sy,ren,renSym,List.map_map,Function.comp_def] using congrArg (List.map (Sym.var (α:=Bool))) V.1
  have TL:=alphaTail f x y raw.1 ps ts ke sz V.2
  have R:=transport (sy u++tail x ps) f g (by
    intro j m;apply iv j
    simp only [patVars_append,Finset.mem_union,mem_sy] at m
    simp;rcases m with M|M
    · exact Or.inr (Or.inl M)
    · rcases memtail x j ps M with k|k <;> tauto)
  have mp:ren f (sy u++tail x ps)=sy v++tail y ts:=by
    change (sy u++tail x ps).map _=_
    rw [List.map_append];exact congrArg₂ List.append rS TL
  rw [mp] at R;exact R.symm
end E3MarkedRuns
