import Mathlib.Tactic
namespace E3HomogeneousAlloc
/-- Token-sequence independent normalization: list the locations of all extra
letters with multiplicity. -/
def massList (n:Nat)(f:Fin n→Nat):List (Fin n):=
 (List.finRange n).flatMap (fun i=>List.replicate (f i) i)
private theorem count_mass (n:Nat)(f:Fin n→Nat)(j:Fin n):(massList n f).count j=f j:=by
 have aux (xs:List (Fin n)):(xs.flatMap (fun i=>List.replicate (f i) i)).count j=xs.count j * f j:=by
   induction xs with
   | nil=>simp
   | cons a xs ih=>
     by_cases e:a=j
     · subst a;simp [ih,Nat.succ_mul,Nat.add_comm]
     · simp [List.count_replicate,ih,e]
 unfold massList;rw [aux]
 have mem:j∈List.finRange n:=List.mem_finRange j
 have N:=List.count_eq_one_of_mem (List.nodup_finRange n) mem
 rw [N,Nat.one_mul]
private theorem length_mass (n:Nat)(f:Fin n→Nat):(massList n f).length=∑ i,f i:=by
 unfold massList
 rw [List.length_flatMap]
 simpa using (Fin.sum_univ_def f).symm
/-- At total multiplicity two the possible extra slots are literally two
singletons (the same gap is allowed), or literally one repeated variable.
No finite truncation of the original gap lengths is used here. -/
theorem layouts (r n:Nat)(d:Fin r→Nat)(g:Fin n→Nat)
 (H:2*(∑ i,d i)+(∑ j,g j)=2):
 ((∀i,d i=0) ∧ ∃x y:Fin n,∀j,g j=(if j=x then 1 else 0)+(if j=y then 1 else 0)) ∨
 (∃x:Fin r,(∀i,d i=if i=x then 1 else 0) ∧ ∀j,g j=0):=by
 let D:=massList r d;let G:=massList n g
 have LD:D.length=∑ i,d i:=length_mass _ _
 have LG:G.length=∑ j,g j:=length_mass _ _
 have CD (i:Fin r):D.count i=d i:=count_mass _ _ _
 have CG (i:Fin n):G.count i=g i:=count_mass _ _ _
 rcases D with _|⟨a,t⟩
 · simp only [List.length_nil] at LD
   have L:G.length=2:=by omega
   have he:=List.eq_getElem_of_length_eq_two G L
   let x:=G[0]'(by omega);let y:=G[1]'(by omega)
   have rep:G=[x,y]:=he
   left;constructor
   · intro i;exact (CD i).symm
   · refine ⟨x,y,?_⟩;intro j
     rw [←CG,rep]
     have hpair (j' x' y':Fin n):List.count j' [x',y']=(if j'=x' then 1 else 0)+(if j'=y' then 1 else 0):=by
       by_cases e:j'=x' <;> by_cases f:j'=y'
       · subst x';subst y';simp
       · subst x';simp [f,Ne.symm f]
       · subst y';simp [e,Ne.symm e]
       · simp [e,f,Ne.symm e,Ne.symm f]
     exact hpair j x y
 · simp only [List.length_cons] at LD
   have tg:t=[]:=List.length_eq_zero_iff.mp (by omega)
   have gg:G=[]:=List.length_eq_zero_iff.mp (by omega)
   right;refine ⟨a,?_,?_⟩
   · intro i;rw [←CD,tg];by_cases hh:i=a
     · subst i;simp
     · simp [Ne.symm hh,hh]
   · intro j;rw [←CG,gg];rfl
end E3HomogeneousAlloc
