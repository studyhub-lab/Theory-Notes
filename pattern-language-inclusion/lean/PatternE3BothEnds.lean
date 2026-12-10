import PatternE3BoundaryCylinder
namespace E3BothEnds
open PatlangInclusionDepth E3BoundaryCylinder
private theorem xor_snoc (u v w:List Bool)(a b c:Bool)(l:u.length=v.length)(m:v.length=w.length):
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
def right (p:Bool×List Bool):List Bool:=p.2++[p.1]
def box (A:Finset (List Bool)):=((Finset.univ:Finset Bool) ×ˢ A).image right
theorem box_card (A:Finset (List Bool)):(box A).card=2*A.card:=by
  unfold box;rw [Finset.card_image_of_injOn]
  · simp
  · rintro ⟨a,u⟩ _ ⟨b,v⟩ _ e
    have eq:=congrArg List.reverse e
    simp [right] at eq
    simp [eq]
theorem right_mem (q:List (Sym Bool))(x:Nat)(fresh:x∉patVars q)(b:Bool)(w:List Bool)(hw:w∈patLang Bool q):
    w++[b]∈patLang Bool (q++[.var x]):=by
  obtain ⟨h,rfl⟩:=hw;refine ⟨introduce h x b,?_⟩
  have eq:evalPat (introduce h x b) q=evalPat h q:=by
    apply evalPat_congr_on_vars;intro i hi;have e:i≠x:=by rintro rfl;exact fresh hi
    simp [introduce,e]
  rw [evalPat_append,eq];simp [evalPat,evalSym,introduce]
theorem erase_fresh_right (q:List (Sym Bool)) (x:Nat) (fresh:x∉patVars q)
    (h:E3AllLengths.bound (q++[.var x])):E3AllLengths.bound q:=by
  refine ⟨fun w m=>m.2,?_⟩
  intro A sub cl
  have mem (a:Bool)(t:List Bool)(mt:t∈A):right (a,t) ∈box A:=by
    apply Finset.mem_image.mpr;exact ⟨(a,t),by simp [mt],rfl⟩
  have ext:∀w∈box A,w∈PatternCompressionAudit.twoStepSlice Bool (q++[.var x]):=by
    intro w hw;obtain ⟨⟨b,t⟩,mt,rfl⟩:=Finset.mem_image.mp hw
    have m:t∈A:=(Finset.mem_product.mp mt).2
    exact ⟨right_mem q x fresh b t (sub t m).1,by have e:=(sub t m).2; simp [right,e]⟩
  have closed:IsXor3Closed (box A):=by
    intro w mw y my z mz
    obtain ⟨⟨a,u⟩,au,rfl⟩:=Finset.mem_image.mp mw
    obtain ⟨⟨b,v⟩,bv,rfl⟩:=Finset.mem_image.mp my
    obtain ⟨⟨c,t⟩,ct,rfl⟩:=Finset.mem_image.mp mz
    have mu:u∈A:=(Finset.mem_product.mp au).2
    have mv:v∈A:=(Finset.mem_product.mp bv).2
    have mt:t∈A:=(Finset.mem_product.mp ct).2
    change zipXor3 (u++[a]) (v++[b]) (t++[c]) ∈ _
    rw [xor_snoc _ _ _ _ _ _ ((sub _ mu).2.trans (sub _ mv).2.symm) ((sub _ mv).2.trans (sub _ mt).2.symm)]
    exact mem _ _ (cl _ mu _ mv _ mt)
  have R:=h.2 _ ext closed
  rw [box_card] at R
  have l:(patVars (q++[Sym.var x])).card=(patVars q).card+1:=by simp [patVars_append,patVars,fresh]
  rw [l,show (patVars q).card+1+3=(patVars q).card+3+1 by omega,pow_succ] at R
  omega
end E3BothEnds