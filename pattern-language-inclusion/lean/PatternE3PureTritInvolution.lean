import PatternE3PureOrbitDispatch
namespace E3PureOrbit
theorem digitlen(d g:Nat):(digits d g).length=d:=by
 induction d generalizing g with | zero=>rfl | succ d ih=>simp [digits,ih]
theorem digitbound(d g:Nat):∀z∈digits d g,z≤2:=by
 induction d generalizing g with
 | zero=>simp [digits]
 | succ d ih=>
   intro z hz;rcases List.mem_cons.mp hz with e|e
   · rw [e];omega
   · exact ih _ _ e
theorem encoded_digits(d g:Nat)(lt:g<3^d):encode (digits d g)=g:=by
 induction d generalizing g with
 | zero=>simp at lt;subst g;rfl
 | succ d ih=>
   have h:g/3<3^d:=by rw [pow_succ] at lt;omega
   simp only [digits,encode,ih _ h];omega
theorem mirror_digits(d g:Nat):digits d (flipGas d g)=(digits d g).reverse:=by
 have b:∀j∈(digits d g).reverse,j≤2:=by simpa using digitbound d g
 have k:=digits_of_encode (digits d g).reverse b
 simpa [flipGas,digitlen] using k
theorem mirror_lt(d g:Nat):flipGas d g<3^d:=by
 have b:∀j∈(digits d g).reverse,j≤2:=by simpa using digitbound d g
 simpa [flipGas,digitlen] using encode_lt (digits d g).reverse b
theorem mirror_twice(d g:Nat)(h:g<3^d):flipGas d (flipGas d g)=g:=by
 change encode (digits d (flipGas d g)).reverse=g
 rw [mirror_digits,List.reverse_reverse,encoded_digits _ _ h]
theorem notkept(d:Nat)(M:List Nat)(i g:Nat)(gi:g<3^d)(inj:mir M (mir M i)=i)
 (h:keep d M i g≠true):keep d M (mir M i) (flipGas d g)=true:=by
 have bad:¬(g<flipGas d g ∨ (g=flipGas d g ∧ i≤mir M i)):=fun e=>h (decide_eq_true e)
 apply decide_eq_true
 rw [mirror_twice d g gi,inj]
 rcases lt_trichotomy (flipGas d g) g with lt|eq|gt
 · exact Or.inl lt
 · right;refine ⟨eq,?_⟩
   have nz:¬i≤mir M i:=fun z=>bad (Or.inr ⟨eq.symm,z⟩)
   omega
 · exact False.elim (bad (Or.inl gt))
end E3PureOrbit