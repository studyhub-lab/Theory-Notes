import PatternE3OriginalRuns
namespace E3AnyMarkedSkeleton
open PatlangInclusionDepth E3OriginalRuns
abbrev Pieces:=List (Sym Bool × List Nat)
def tail:Pieces→List (Sym Bool)
  | []=>[]
  | (a,u)::ps=>[a]++sy u++tail ps
def keys (ps:Pieces):List (Sym Bool):=ps.map Prod.fst
def pool (ps:Pieces):List Nat:=ps.flatMap Prod.snd
def cut (ps:Pieces):Pieces:=ps.map (fun (a,u)=>(a,u.take 2))
theorem tail_vars (j:Nat)(ps:Pieces):j∈patVars (tail ps) ↔ j∈patVars (keys ps) ∨ j∈pool ps:=by
  induction ps with
  | nil=>simp [tail,keys,pool,patVars]
  | cons h ps ih=>
    obtain ⟨a,u⟩:=h
    cases a <;> simp [tail,keys,pool,patVars,patVars_append,mem_sy] at ih ⊢ <;> rw [ih] <;> simp only [or_assoc, or_left_comm, or_comm]
/-- No bound on the number, names, or multiplicities of marked variables or constants. -/
theorem marked_runs (pre:List (Sym Bool))(u:List Nat)(ps:Pieces)
    (nd:(u++pool ps).Nodup)
    (sep:∀j∈u++pool ps,j∉patVars pre ∧ j∉patVars (keys ps)):
    E3AllLengths.bound (pre++sy u++tail ps) ↔ E3AllLengths.bound (pre++sy (u.take 2)++tail (cut ps)):=by
  obtain ⟨nu,np,dis⟩:=List.nodup_append.mp nd
  have front:=clip pre (tail ps) u nu (by
    intro j mj
    have J:=sep j (List.mem_append_left _ mj)
    refine ⟨J.1,?_⟩
    intro m
    rcases (tail_vars j ps).mp m with a|b
    · exact J.2 a
    · exact dis j mj j b rfl)
  apply front.trans
  cases ps with
  | nil=>rfl
  | cons h tl=>
    obtain ⟨a,v⟩:=h
    have H:pool ((a,v)::tl)=v++pool tl:=rfl
    rw [H] at np dis sep
    let prefx:=pre++sy (u.take 2)++[a]
    have Y:=marked_runs prefx v tl np (by
      intro j mj
      have J:=sep j (List.mem_append_right _ mj)
      have U:j∉u.take 2:=by intro H;exact dis j ((List.take_sublist 2 u).subset H) j mj rfl
      have Jk:j∉patVars ([a]++keys tl):=by simpa [keys] using J.2
      simp only [patVars_append,Finset.mem_union,not_or] at Jk
      exact ⟨by simp [prefx,patVars_append,mem_sy,J.1,U,Jk.1],Jk.2⟩)
    simpa [tail,cut,prefx,List.append_assoc] using Y
termination_by ps.length
end E3AnyMarkedSkeleton