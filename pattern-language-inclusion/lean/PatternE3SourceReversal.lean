import PatternE3OneLiteralSat0
namespace E3SourceReversal
open PatlangInclusionDepth
def revSub (h:GroundSubst Bool):GroundSubst Bool:=⟨fun x=>(h.toFun x).reverse,by simp [h.nonempty]⟩
theorem revEval (q:List (Sym Bool))(h:GroundSubst Bool):evalPat (revSub h) q.reverse=(evalPat h q).reverse:=by
  induction q with | nil=>rfl | cons a q ih=>
    cases a <;> simp [List.reverse_cons,evalPat_append,evalPat,evalSym,revSub,List.reverse_append] at ih ⊢ <;> simp [ih]
theorem mem (q:List (Sym Bool))(w:List Bool)(m:w∈patLang Bool q):w.reverse∈patLang Bool q.reverse:=by
  obtain ⟨h,rfl⟩:=m;exact ⟨revSub h,revEval q h⟩
theorem snoc (u v w:List Bool)(a b c:Bool)(l:u.length=v.length)(m:v.length=w.length):
    zipXor3 (u++[a]) (v++[b]) (w++[c]) = zipXor3 u v w ++ [xor3 a b c]:=by
  induction u generalizing v w with
  | nil=> cases v <;> cases w <;> simp_all [zipXor3]
  | cons d t ih=>
    cases v with
    | nil=>simp at l
    | cons e v=>cases w with
      | nil=>simp at m
      | cons f w=>
        simp only [List.length_cons,Nat.add_right_cancel_iff] at l m
        simpa [zipXor3] using congrArg (List.cons (xor3 d e f)) (ih v w l m)
theorem revXor (u v w:List Bool)(l:u.length=v.length)(m:v.length=w.length):
    zipXor3 u.reverse v.reverse w.reverse=(zipXor3 u v w).reverse:=by
  induction u generalizing v w with
  | nil=>cases v <;> cases w <;> simp_all [zipXor3]
  | cons a u ih=>cases v with
    | nil=>simp at l
    | cons b v=>cases w with
      | nil=>simp at m
      | cons c w=>
        simp only [List.length_cons,Nat.add_right_cancel_iff] at l m
        simp only [List.reverse_cons,zipXor3]
        rw [snoc u.reverse v.reverse w.reverse a b c (by simpa using l) (by simpa using m),ih v w l m]
theorem vars (q:List (Sym Bool)):patVars q.reverse=patVars q:=by
  induction q with
  | nil=>rfl
  | cons a q ih=>cases a <;> simp [List.reverse_cons,patVars_append,patVars,ih]
theorem transfer(q:List (Sym Bool))(h:E3AllLengths.bound q.reverse):E3AllLengths.bound q:=by
  refine ⟨fun w m=>m.2,?_⟩
  intro A incl cl
  let C:=A.image List.reverse
  have subsets:∀w∈C,w∈PatternCompressionAudit.twoStepSlice Bool q.reverse:=by
    intro w mw;obtain ⟨v,mv,rfl⟩:=Finset.mem_image.mp mw
    exact ⟨mem _ _ (incl v mv).1,by simpa using (incl v mv).2⟩
  have closed:IsXor3Closed C:=by
    intro u mu v mv w mw
    obtain ⟨i,mi,rfl⟩:=Finset.mem_image.mp mu;obtain ⟨j,mj,rfl⟩:=Finset.mem_image.mp mv
    obtain ⟨k,mk,rfl⟩:=Finset.mem_image.mp mw
    rw [revXor _ _ _ ((incl i mi).2.trans (incl j mj).2.symm) ((incl j mj).2.trans (incl k mk).2.symm)]
    exact Finset.mem_image.mpr ⟨_,cl _ mi _ mj _ mk,rfl⟩
  have size:C.card=A.card:=Finset.card_image_of_injOn (by intro u _ v _ eq;simpa using congrArg List.reverse eq)
  have hh:=h.2 C subsets closed;rwa [size,vars] at hh
end E3SourceReversal
