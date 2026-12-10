import PatternSingleLiteralAllLengths
namespace E3HomogeneousLower
open PatlangInclusionDepth E3CanonicalTransport
def pr (i:Fin 3)(x:Bool×Bool):Bool:=if i=0 then x.1 else if i=1 then x.2 else Bool.xor x.1 x.2
private theorem collide (x y:Bool×Bool):∃i:Fin 3,pr i x=pr i y:=by
 rcases x with ⟨a,b⟩;rcases y with ⟨c,d⟩;cases a <;> cases b <;> cases c <;> cases d <;> decide
private theorem fresh {β:Type}(x:Nat)(s:List Nat)(hx:x∉s)(y:β)(g:Nat→β):
 (x::s).map (fun j=>if j=x then y else g j)=y::s.map g:=by
 rw [List.map_cons,if_pos rfl]
 congr 1
 apply List.map_congr_left
 intro j m
 have jx:j≠x:=by intro e;subst j; exact hx m
 simp [jx]
private theorem no_debt {β:Type}(base:β)(s:List Nat)(C:s.length≤s.toFinset.card)(L:List β)
 (h:L.length=s.length):∃g:Nat→β,s.map g=L:=by
 induction s generalizing L with
 | nil=>have H:L=[]:=List.length_eq_zero_iff.mp h;exact ⟨fun _=>base,by simp [H]⟩
 | cons x s ih=>
   cases L with
   | nil=>simp at h
   | cons b L=>
     have sz:=s.toFinset_card_le
     have hx:x∉s:=by intro m;rw [List.toFinset_cons,Finset.insert_eq_of_mem (List.mem_toFinset.mpr m)] at C;simp only [List.length_cons] at C;omega
     rw [List.toFinset_cons,Finset.card_insert_of_notMem (by simpa using hx)] at C
     obtain ⟨f,hf⟩:=ih (by simpa using C) L (by simpa using h)
     exact ⟨_,(fresh x s hx b f).trans (congrArg (List.cons b) hf)⟩
/-- Any binary label pair coloring of positions admits one of three nonzero
projections that is realizable by a unit-letter assignment of every variable.
There can be at most one repeat (counted with multiplicity). -/
theorem singly_duplicated_names (s:List Nat)(E:s.length≤s.toFinset.card+1)
 (L:List (Bool×Bool))(h:L.length=s.length):
 ∃i:Fin 3,∃g:Nat→Bool,s.map g=L.map (pr i):=by
 induction s generalizing L with
 | nil=>have H:L=[]:=List.length_eq_zero_iff.mp h; exact ⟨0,fun _=>false,by simp [H]⟩
 | cons x s ih=>
   cases L with
   | nil=>simp at h
   | cons b L=>
     have ls:L.length=s.length:=by simpa using h
     by_cases m:x∈s
     · rw [List.toFinset_cons,Finset.insert_eq_of_mem (List.mem_toFinset.mpr m)] at E
       obtain ⟨f,hf⟩:=no_debt (false,false) s (by simpa using E) L ls
       obtain ⟨i,H⟩:=collide (f x) b
       exact ⟨i,pr i ∘ f,by simp [List.map_map,←hf,H]⟩
     · rw [List.toFinset_cons,Finset.card_insert_of_notMem (by simpa using m)] at E
       obtain ⟨i,f,H⟩:=ih (by simp only [List.length_cons] at E;omega) L ls
       exact ⟨i,_,(fresh x s m (pr i b) f).trans (congrArg (List.cons (pr i b)) H)⟩
private theorem realizations {α:Type}(s:List (Sym α))(pure:IsTerminalFree s)(g:Nat→α):
 s.map (evalUnitSym g)=(names s).map g:=by
 induction s with
 | nil=>rfl
 | cons t s ih=>cases t with
   | const c=>exact False.elim pure
   | var x=>exact congrArg (List.cons (g x)) (ih pure)
/-- The conclusion is membership of the ACTUAL shortest layer on the original
alphabet, not a stand-alone assertion about binary strings or an affine proxy. -/
theorem original_shortest_projection {α:Type}(p:List (Sym α))(pure:IsTerminalFree p)(ep:excess p≤1)
 (encode:Bool→α)(L:List (Bool×Bool))(h:L.length=p.length):
 ∃i:Fin 3,(L.map (encode ∘ pr i))∈shortestSlice α p:=by
 have seteq:(names p).toFinset=patVars p:=by ext x;simp [mem_names]
 have len:(names p).length=p.length:=by
   induction p with
   | nil=>rfl
   | cons t p ih=>cases t with
     | const c=>exact False.elim pure
     | var x=>
       have X:=congrArg List.length (realizations (.var x::p) pure (fun _=>encode false))
       simpa using X.symm
 obtain ⟨i,g,G⟩:=singly_duplicated_names (names p) (by rw [seteq,len];unfold excess at ep;omega) L (h.trans len.symm)
 refine ⟨i,⟨unitSubst (encode ∘ g),?_⟩,by simpa using h⟩
 rw [evalPat_unitSubst,realizations p pure]
 simpa [List.map_map,Function.comp_def] using congrArg (List.map encode) G
end E3HomogeneousLower
