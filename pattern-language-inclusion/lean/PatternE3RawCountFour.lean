import PatternE3FourOccurrences
namespace E3RawCountFour
open PatlangInclusionDepth E3OriginalRuns E3GapTransport E3FourOccurrences
def split (x:Nat) : List Nat→List Nat × List (List Nat)
  | []=>([],[])
  | a::s=>let (t,ts):=split x s
          if a=x then ([],t::ts) else (a::t,ts)
theorem split_spec (x:Nat)(s:List Nat) :
    let z:=split x s
    gaps x (z.1::z.2)=s ∧ z.2.length=s.count x ∧ (z.1::z.2).flatten=s.filter (· != x):=by
  induction s with
  | nil=>simp [split,gaps]
  | cons a s ih=>
    dsimp only at ih ⊢
    generalize eq:split x s=z at ih ⊢
    obtain ⟨t,ts⟩:=z
    rcases ih with ⟨E,L,raw⟩
    simp only [Prod.fst,Prod.snd] at E L raw
    rw [split,eq]
    have head:gaps x ((a::t)::ts)=a::gaps x (t::ts):=by cases ts <;> rfl
    by_cases ax:a=x
    · subst a
      change _;simp [gaps,E,L,List.count_cons,←raw]
    · simp [ax,head,E,L,List.count_cons,←raw]
theorem eraseFacts (x:Nat)(s:List Nat) :
    (s.filter (· != x)).length+s.count x=s.length ∧
    insert x (patVars (sy (s.filter (· != x))))=insert x (patVars (sy s)):=by
  induction s with
  | nil=>simp [sy,patVars]
  | cons a s ih=>
    by_cases ax:a=x
    · subst a;obtain ⟨L,C⟩:=ih;constructor
      · simpa [List.count_cons,Nat.add_assoc] using congrArg Nat.succ L
      · simpa [sy,patVars] using C
    · have C:=ih.2;have L:=ih.1
      simp [sy,List.count_cons,patVars,ax,Finset.insert_comm x a,L,Nat.succ_add] at C ⊢
      exact congrArg (insert a) C
theorem zero_nodup (s:List Nat)(L:(patVars (sy s)).card=s.length):s.Nodup:=by
  induction s with
  | nil=>simp
  | cons a s ih=>
    have up: (patVars (sy s)).card≤s.length:=by simpa [sy] using patVars_card_le_length (sy s)
    have eq:(insert a (patVars (sy s))).card=s.length+1:=L
    by_cases m:a ∈patVars (sy s)
    · rw [Finset.insert_eq_of_mem m] at eq;omega
    · rw [Finset.card_insert_of_notMem m] at eq
      exact List.nodup_cons.mpr ⟨fun e=> m ((mem_sy a s).2 e),ih (by omega)⟩
theorem four_lowers (x:Nat)(s:List Nat)(ct:s.count x=4):
    3≤s.length-(patVars (sy s)).card ∧
    ((s.length-(patVars (sy s)).card=3)→(x::s.filter (· !=x)).Nodup):=by
  have M:x∈s:=List.count_pos_iff.mp (by omega)
  have f:=eraseFacts x s
  have no:x∉patVars (sy (s.filter (· !=x))):=by simp [mem_sy]
  have eq:=congrArg Finset.card f.2
  rw [Finset.card_insert_of_notMem no,Finset.insert_eq_of_mem ((mem_sy x s).2 M)] at eq
  have up:=patVars_card_le_length (sy (s.filter (· !=x)))
  simp only [sy,List.length_map] at up
  change (patVars (sy (s.filter (· !=x)))).card≤_ at up
  obtain ⟨L,_⟩:=f
  exact ⟨by omega,fun e=>List.nodup_cons.mpr ⟨by simp,zero_nodup _ (by omega)⟩⟩
theorem by_variable_count (s:List Nat)(x:Nat)(ct:s.count x=4)(ex:excess (sy s)=3):
    E3AllLengths.bound (sy s):=by
  obtain ⟨a,ts,E⟩ : ∃a ts,split x s=(a,ts):=⟨_,_,Prod.eta _ |>.symm⟩
  have P:=split_spec x s
  simp only [E,Prod.fst,Prod.snd] at P
  rcases P with ⟨word,L,flat⟩
  have four:ts.length=4:=L.trans ct
  obtain ⟨i,j,k,b,rfl⟩:∃i j k b,ts=[i,j,k,b]:=by
    cases ts with | nil=>simp at four | cons i t=>
      cases t with | nil=>simp at four | cons j t=>
        cases t with | nil=>simp at four | cons k t=>
          cases t with | nil=>simp at four | cons b t=>
            cases t <;> simp_all
  have nd: (x::[a,i,j,k,b].flatten).Nodup:=by
    rw [flat];apply (four_lowers x s ct).2;simpa [excess,sy] using ex
  exact word ▸ raw_four x a i j k b nd
end E3RawCountFour
