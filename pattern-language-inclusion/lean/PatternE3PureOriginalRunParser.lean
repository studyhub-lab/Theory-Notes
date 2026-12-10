import PatternE3ArbitraryMarkedTransport
import PatternE3PureMultiplicityPartitions
namespace E3PureRuns
open PatlangInclusionDepth E3GapWeave E3CanonicalTransport E3OriginalRuns
abbrev Seg:=Nat × List Nat
def scan (xs:List Nat):List Nat→List Nat × List Seg
 | []=>([],[])
 | h::s=>let (u,ps):=scan xs s
         if h∈xs then ([],(h,u)::ps) else (h::u,ps)
def marks (ps:List Seg):List Nat:=ps.map Prod.fst
def gaps (ps:List Seg):List (List Nat):=ps.map Prod.snd
def emit:List Seg→List Nat
 | []=>[]
 | (h,u)::ps=>h::(u++emit ps)
theorem spell(s:List Seg):weave (sy (marks s)) (gaps s)=sy (emit s):=by
 induction s with
 | nil=>rfl
 | cons h ps ih=>rcases h with ⟨x,u⟩
                 change .var x::(sy u++weave (sy (marks ps)) (gaps ps))=.var x::sy (u++emit ps)
                 rw [ih];simp [sy]
theorem split_spec (xs s:List Nat):
 let (u,ps):=scan xs s
 u++emit ps=s ∧ marks ps=s.filter (· ∈ xs) ∧ u++(gaps ps).flatten=s.filter (· ∉ xs):=by
 induction s with
 | nil=>simp [scan,emit,marks,gaps]
 | cons h s ih=>
   dsimp only at ih ⊢
   generalize k:scan xs s=z at ih ⊢
   obtain ⟨u,ps⟩:=z;rw [scan,k]
   rcases ih with ⟨a,b,c⟩
   by_cases m:h∈xs <;> simp [m,emit,marks,gaps] at b c ⊢ <;> exact ⟨a,b,c⟩
theorem single_fresh (xs s:List Nat)(nx:xs.Nodup)(h:∀i∈s,i∉xs→s.count i=1):
 (xs++s.filter (· ∉xs)).Nodup:=by
 apply List.nodup_append.mpr
 refine ⟨nx,List.nodup_iff_count_eq_one.mpr ?_,?_⟩
 · intro i f
   have a:=List.mem_filter.mp f
   have m:i∉xs:=by simpa using a.2
   rw [List.count_filter (by simpa using m),h i a.1 m]
 · intro i mi j mj eq
   have w:=List.mem_filter.mp mj
   exact (show j∉xs by simpa using w.2) (eq ▸ mi)
/-- Original source equality and joint freshness, for any number of named repeated variables. -/
theorem original_decomposition (xs s:List Nat)(nx:xs.Nodup)
 (h:∀i∈s,i∉xs→s.count i=1):
 ∃(u:List Nat)(ps:List Seg),
 sy s=around (sy (marks ps)) (u::gaps ps) ∧
 marks ps=s.filter (· ∈xs) ∧ (xs++(u::gaps ps).flatten).Nodup:=by
 obtain ⟨u,ps,k⟩:∃u ps,scan xs s=(u,ps):=⟨_,_,Prod.eta _ |>.symm⟩
 have X:=split_spec xs s;rw [k] at X
 rcases X with ⟨out,m,g⟩
 refine ⟨u,ps,?_,m,?_⟩
 · change sy s=sy u++weave _ _
   rw [spell,←out];simp [sy]
 · simp only [List.flatten_cons,g];exact single_fresh xs s nx h
end E3PureRuns