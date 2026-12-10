import PatternE3CanonicalTransport
namespace E3AlphabetReflection
open PatlangInclusionDepth
def flip (w:List Bool):List Bool:=w.map Bool.not
def token : Sym Bool→Sym Bool | .const b=>.const (!b) | .var x=>.var x
def pattern (q:List (Sym Bool)):=q.map token
theorem twice_word (w:List Bool):flip (flip w)=w:=by induction w with | nil=>rfl | cons h t ih=>simpa [flip] using ih
theorem twice_pattern (q:List (Sym Bool)):pattern (pattern q)=q:=by
  induction q with | nil=>rfl | cons h t ih=>cases h <;> simp [pattern,token] at ih ⊢ <;> exact ih
theorem same_vars (q:List (Sym Bool)):patVars (pattern q)=patVars q:=by
  induction q with | nil=>rfl | cons h t ih=>cases h <;> simp [pattern,token,patVars] at ih ⊢ <;> simp [ih]
def conjugate (h:GroundSubst Bool):GroundSubst Bool where
  toFun x:=flip (h.toFun x)
  nonempty x:=by simpa [flip] using h.nonempty x
theorem spelling (h:GroundSubst Bool)(q:List (Sym Bool)):evalPat (conjugate h) (pattern q)=flip (evalPat h q):=by
  induction q with
  | nil=>rfl
  | cons s q ih=>cases s <;> simp [evalPat,evalSym,flip,pattern,token,conjugate] at ih ⊢ <;> exact ih
theorem word_member {w:List Bool} {q:List (Sym Bool)} (h:w∈patLang Bool q):flip w∈patLang Bool (pattern q):=by
  obtain ⟨g,rfl⟩:=h;exact ⟨conjugate g,spelling g q⟩
theorem odd_xor (u v w:List Bool):zipXor3 (flip u) (flip v) (flip w)=flip (zipXor3 u v w):=by
  induction u generalizing v w with
  | nil=>rfl
  | cons a u ih=>cases v with
    | nil=>rfl
    | cons b v=>cases w with
      | nil=>rfl
      | cons c w=>
        have rule:xor3 (!a) (!b) (!c) = !(xor3 a b c):=by cases a <;> cases b <;> cases c <;> decide
        change _::_ = _::_
        rw [rule];exact congrArg (List.cons (!(xor3 a b c))) (ih v w)
theorem transfer (q:List (Sym Bool))(p:E3AllLengths.bound (pattern q)):E3AllLengths.bound q:=by
  refine ⟨fun w m=>m.2,?_⟩
  intro A incl cl
  let C:=A.image flip
  have mem:∀w∈C,w∈PatternCompressionAudit.twoStepSlice Bool (pattern q):=by
    intro w hw;obtain ⟨t,mt,rfl⟩:=Finset.mem_image.mp hw
    exact ⟨word_member (incl t mt).1,by simpa [flip,pattern] using (incl t mt).2⟩
  have closed:IsXor3Closed C:=by
    intro x mx y my z mz
    obtain ⟨a,ma,rfl⟩:=Finset.mem_image.mp mx
    obtain ⟨b,mb,rfl⟩:=Finset.mem_image.mp my
    obtain ⟨c,mc,rfl⟩:=Finset.mem_image.mp mz
    rw [odd_xor];exact Finset.mem_image.mpr ⟨_,cl _ ma _ mb _ mc,rfl⟩
  have size:C.card=A.card:=Finset.card_image_of_injOn (by
    intro u _ v _ same;simpa [twice_word] using congrArg flip same)
  have R:=p.2 C mem closed
  rwa [size,same_vars] at R
theorem invariant (q:List (Sym Bool)):E3AllLengths.bound (pattern q)↔E3AllLengths.bound q:=by
  constructor
  · exact transfer q
  · intro h;apply transfer;simpa [twice_pattern] using h
end E3AlphabetReflection