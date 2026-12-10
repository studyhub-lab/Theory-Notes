import PatternE3OneLiteralDef
import PatternE3AlphabetReflection
namespace E3OneLiteral
open PatlangInclusionDepth E3FourCopies
abbrev Saturated:Prop:=∀(p:Fin 4)(i j k:Fin 3),E3AllLengths.bound (L 2 (R 2 (E3OneLiteral.inner p false i j k)))
theorem flip_gap (z:Nat)(v:Fin 3):E3AlphabetReflection.pattern (gap z v)=gap z v:=by
  fin_cases v <;> rfl
theorem flip_mark (x:Nat)(b:Bool)(p j:Fin 4):E3AlphabetReflection.token (mark x b p j)=mark x (!b) p j:=by
  by_cases m:j=p <;> simp [mark,m,E3AlphabetReflection.token]
theorem full (H:Saturated)(p:Fin 4)(b:Bool)(i j k:Fin 3):E3AllLengths.bound (L 2 (R 2 (E3OneLiteral.inner p b i j k))):=by
  cases b with
  | false=>exact H p i j k
  | true=>
    apply E3AlphabetReflection.transfer
    have G:∀ z v,(gap z v).map E3AlphabetReflection.token=gap z v:=flip_gap
    have V:∀z:Nat,E3AlphabetReflection.token (.var z)=.var z:=fun _=>rfl
    simpa [E3AlphabetReflection.pattern,E3OneLiteral.inner,L,R,List.map_append,
      V,flip_mark,G] using H p i j k
theorem midFree (v:Nat)(hv:20≤v)(p:Fin 4)(b:Bool)(i j k:Fin 3):
    v∉patVars (E3OneLiteral.inner p b i j k):=by
  have gapFree:∀z:Nat, z≤6→∀u:Fin 3,v∉patVars (gap z u):=by
    intro z hz u;fin_cases u <;> simp [gap,patVars] <;> omega
  have M:∀h:Fin 4,v∉patVars [mark 0 b p h]:=by
    intro h;by_cases m:h=p <;> simp [mark,m,patVars] <;> omega
  simp only [E3OneLiteral.inner,patVars_append,Finset.mem_union,not_or]
  exact ⟨⟨⟨⟨⟨⟨M 0,gapFree 2 (by decide) i⟩,M 1⟩,gapFree 4 (by decide) j⟩,M 2⟩,gapFree 6 (by decide) k⟩,M 3⟩
theorem allEnds (H:Saturated)(p:Fin 4)(b:Bool)(a z i j k:Fin 3):E3AllLengths.bound (L a (R z (E3OneLiteral.inner p b i j k))):=by
  let q:=E3OneLiteral.inner p b i j k
  have fresh:∀v:Nat,20≤v→v∉patVars q:=fun v h=>midFree v h _ _ _ _ _
  apply peelL
  · fin_cases z <;> first | exact fresh 100 (by decide) | simpa [R,patVars_append,patVars] using fresh 100 (by decide) 
  · fin_cases z <;> first | exact fresh 101 (by decide) | simpa [R,patVars_append,patVars] using fresh 101 (by decide) 
  have rr:E3AllLengths.bound (R z (L 2 q)):=by
    apply peelR
    · simp [L,patVars,fresh 102 (by decide)]
    · simp [L,patVars,fresh 103 (by decide)]
    · simpa [q,L,R] using full H p b i j k
  fin_cases z <;> exact rr
end E3OneLiteral
