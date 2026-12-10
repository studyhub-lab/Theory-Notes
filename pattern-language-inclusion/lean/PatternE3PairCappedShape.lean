import PatternE3GapWeave
namespace E3PairCapped
open PatlangInclusionDepth E3CanonicalTransport E3OriginalRuns E3GapWeave E3TwoPairFinite
def digit (g:Fin 81)(j:Nat):Nat:=g.val/3^j%3
def ns (i n:Nat):List Nat:=(List.range n).map (fun u=>i+u)
def blocks (g:Fin 81):List (List Nat):=
 [ns 5 (digit g 0),ns 7 (digit g 1),ns 9 (digit g 2),ns 11 (digit g 3)]
def body (p:Fin 5)(m:Fin 3)(g:Fin 81):List Mark:=weave (order p m) (blocks g)
theorem source_shape (p:Fin 5)(m:Fin 3)(g:Fin 81):
 source p m g=sy [3,4]++body p m g++sy [13,14]:=by
 fin_cases p <;> fin_cases m <;>
   simp [source,sy,body,blocks,ns,digit,weave,order,four,putGaps,List.map_map,Function.comp_def,
         List.range_succ,List.append_assoc]
theorem key_vars (p:Fin 5)(m:Fin 3):∀i∈patVars (order p m),i=0 ∨ i=1:=by
 fin_cases p <;> fin_cases m <;> decide
theorem mem_ns (i n u:Nat):u∈ns i n ↔ ∃a<n, u=i+a:=by
 simp only [ns,List.mem_map,List.mem_range];constructor
 · rintro ⟨a,h,e⟩;exact ⟨a,h,e.symm⟩
 · rintro ⟨a,h,rfl⟩;exact ⟨a,h,rfl⟩
theorem names_inner (g:Fin 81)(i:Nat)(hi:i∈(blocks g).flatten):(5 ≤ i) ∧ (i ≤ 12):=by
 have dd:∀j,digit g j<3:=fun j=>Nat.mod_lt _ (by decide)
 simp only [blocks,List.flatten_cons,List.flatten_nil,List.mem_append,List.not_mem_nil,or_false,mem_ns] at hi
 rcases hi with ⟨a,h,rfl⟩|⟨a,h,rfl⟩|⟨a,h,rfl⟩|⟨a,h,rfl⟩ <;>
   have h0:=dd 0 <;> have h1:=dd 1 <;> have h2:=dd 2 <;> have h3:=dd 3 <;> omega
theorem body_small (p:Fin 5)(m:Fin 3)(g:Fin 81)(i:Nat)(h:i∈patVars (body p m g)):
 i=0 ∨ i=1 ∨ (5 ≤ i) ∧ (i ≤ 12):=by
 rcases mem_weave _ _ h with a|z
 · rcases key_vars p m i a with h|h <;> tauto
 · exact Or.inr (Or.inr (names_inner g i z))
end E3PairCapped
