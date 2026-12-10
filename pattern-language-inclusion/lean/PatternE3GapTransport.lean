import PatternE3FourCopies
namespace E3GapTransport
open PatlangInclusionDepth
open E3CanonicalTransport
theorem rename (s t:List Nat)(hs:s.Nodup)(ht:t.Nodup)(l:s.length=t.length):
    ∃ f g:Nat→Nat,s.map f=t ∧ ∀j∈s,g (f j)=j:=by
  induction s generalizing t with
  | nil=>cases t with
    | nil=>exact ⟨id,id,rfl,by simp⟩
    | cons _ _=>simp at l
  | cons a s ih=>cases t with
    | nil=>simp at l
    | cons b t=>
      obtain ⟨ha,ms⟩:=List.nodup_cons.mp hs
      obtain ⟨hb,mt⟩:=List.nodup_cons.mp ht
      obtain ⟨f,g,eq,inv⟩:=ih t ms mt (by simpa using l)
      let F:=fun z=>if z=a then b else f z
      let G:=fun z=>if z=b then a else g z
      have stable:∀z∈s,F z=f z:=by intro z mz;have neq:z≠a:=fun h=>ha (h ▸ mz);simp [F,neq]
      refine ⟨F,G,?_,?_⟩
      · simp only [List.map_cons];rw [List.map_congr_left stable,eq];simp [F]
      · intro j m;rcases List.mem_cons.mp m with rfl|mj
        · simp [F,G]
        · have bound:f j∈t:=eq ▸ List.mem_map_of_mem mj
          have en:f j≠b:=by rintro ee;exact hb (ee ▸ bound)
          rw [stable j mj];simp [G,en,inv j mj]
theorem split_map (f:Nat→Nat)(ss ts:List (List Nat))
    (lens:ss.map List.length=ts.map List.length)(eq:ss.flatten.map f=ts.flatten):
    ss.map (List.map f)=ts:=by
  induction ss generalizing ts with
  | nil=>cases ts <;> simp_all
  | cons s ss ih=>cases ts with
    | nil=>simp at lens
    | cons t ts=>
      simp only [List.map_cons,List.cons.injEq] at lens
      simp only [List.flatten_cons,List.map_append] at eq
      have S:=List.append_inj eq (by simpa using lens.1)
      simp [S.1,ih ts lens.2 S.2]
def gaps (x:Nat): List (List Nat)→List Nat
  | []=>[]
  | [s]=>s
  | s::t::ss=>s++[x]++gaps x (t::ss)
theorem mapped_gaps (f:Nat→Nat)(x:Nat)(ss:List (List Nat)):
    (gaps x ss).map f=gaps (f x) (ss.map (List.map f)):=by
  match ss with
  | []=>rfl
  | [s]=>rfl
  | s::t::ss=>simp [gaps,mapped_gaps f x (t::ss)]
theorem mem_gap (x j:Nat)(ss:List (List Nat))(m:j∈gaps x ss):j∈x::ss.flatten:=by
  match ss with
  | []=>simp [gaps] at m
  | [s]=>simp [gaps] at m; simp [m]
  | s::t::ss=>
    simp only [gaps,List.mem_append,List.mem_singleton] at m
    rcases m with (p|p)|p
    · simp [p]
    · simp [p]
    · have prev:=mem_gap x j (t::ss) p
      simp only [List.mem_cons,List.flatten_cons,List.mem_append] at prev ⊢;tauto
theorem alpha (x y:Nat)(ss ts:List (List Nat))
    (hs:(x::ss.flatten).Nodup)(ht:(y::ts.flatten).Nodup)
    (lens:ss.map List.length=ts.map List.length):
    E3AllLengths.bound ((gaps x ss).map (Sym.var (α:=Bool))) ↔
    E3AllLengths.bound ((gaps y ts).map Sym.var):=by
  have fl:ss.flatten.length=ts.flatten.length:=by simpa only [List.length_flatten] using congrArg List.sum lens
  obtain ⟨f,g,eq,iv⟩:=rename _ _ hs ht (by simpa using fl)
  simp only [List.map_cons,List.cons.injEq] at eq
  have mp:ren f ((gaps x ss).map (Sym.var (α:=Bool)))=(gaps y ts).map Sym.var:=by
    have E:=mapped_gaps f x ss
    rw [eq.1,split_map f ss ts lens eq.2] at E
    have C:=congrArg (List.map (Sym.var (α:=Bool))) E
    simpa [ren,renSym,List.map_map,Function.comp_def] using C
  have ivv:∀j∈patVars ((gaps x ss).map (Sym.var (α:=Bool))),g (f j)=j:=by
    intro j m
    have z:Sym.var j ∈ (gaps x ss).map (Sym.var (α:=Bool)) :=(var_mem _ _).mpr m
    have mm:j∈gaps x ss:=by simpa using z
    exact iv j (mem_gap x j ss mm)
  have Z:=transport ((gaps x ss).map (Sym.var (α:=Bool))) f g ivv
  rw [mp] at Z;exact Z.symm
end E3GapTransport
