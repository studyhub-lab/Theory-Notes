import PatternE3FourCopies
namespace E3OriginalRuns
open PatlangInclusionDepth
def sy (x : List Nat) : List (Sym Bool) := x.map Sym.var
theorem mem_sy (x:Nat)(s:List Nat):x∈patVars (sy s) ↔ x∈s:=by
  induction s with
  | nil=>simp [sy,patVars]
  | cons a s ih=>simp [sy,patVars] at ih ⊢;exact or_congr_right ih
theorem clip (l r:List (Sym Bool))(s:List Nat)(nd:s.Nodup)
    (fresh:∀x∈s,x∉patVars l ∧ x∉patVars r):
    E3AllLengths.bound (l++sy s++r) ↔ E3AllLengths.bound (l++sy (s.take 2)++r):=by
  match s with
  | []=>rfl
  | [a]=>rfl
  | [a,b]=>rfl
  | a::b::c::t=>
    have parts : (a≠b ∧ a≠c ∧ a∉t) ∧ (b≠c ∧ b∉t) ∧ c∉t ∧ t.Nodup :=by
      simpa [List.nodup_cons,not_or] using nd
    rcases parts with ⟨⟨ab,ac,at'⟩,⟨bc,bt⟩,ct,nt⟩
    have fa:=fresh a (by simp);have fb:=fresh b (by simp);have fc:=fresh c (by simp)
    have only:=@PatternCompressionAudit.twoStepSlice_hasAffineBound_three_singleton_iff
       l (sy t++r) a b c ab ac bc fa.1 (by simp [patVars_append,mem_sy,at',fa.2])
       fb.1 (by simp [patVars_append,mem_sy,bt,fb.2]) fc.1 (by simp [patVars_append,mem_sy,ct,fc.2])
    have smaller:=clip l r (a::b::t) (by simp [List.nodup_cons,ab,at',bt,nt])
      (by intro i hi;apply fresh;simp only [List.mem_cons] at hi ⊢;tauto)
    have J:E3AllLengths.bound (l++sy (a::b::c::t)++r) ↔ E3AllLengths.bound (l++sy (a::b::t)++r):=by
      simpa [E3AllLengths.bound,sy,List.append_assoc] using only
    exact J.trans (by simpa using smaller)
termination_by s.length
end E3OriginalRuns
