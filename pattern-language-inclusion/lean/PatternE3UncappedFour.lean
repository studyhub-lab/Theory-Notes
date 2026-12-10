import PatternE3RawCountFour
namespace E3UncappedFour
open PatlangInclusionDepth E3OriginalRuns E3CanonicalTransport E3RawCountFour
theorem name_length (q:List (Sym Bool)):(names q).length≤q.length:=by
  induction q with
  | nil=>simp [names]
  | cons a q ih=> cases a <;> simp [names] at ih ⊢ <;> omega
theorem name_vars (q:List (Sym Bool)):patVars (sy (names q))=patVars q:=by
  ext j;rw [mem_sy,mem_names]
theorem name_count (q:List (Sym Bool))(x:Nat):(names q).count x=q.count (.var x):=by
  induction q with
  | nil=>simp [names]
  | cons a q ih=>cases a with
    | const b=>simpa [names,List.count_cons] using ih
    | var j=>by_cases e:j=x <;> simp [names,List.count_cons,e,ih,beq_iff_eq] at ih ⊢
theorem restore (q:List (Sym Bool))(eq:(names q).length=q.length):sy (names q)=q:=by
  induction q with
  | nil=>rfl
  | cons a q ih=>cases a with
    | const b=>
      have up:=name_length q
      have e:(names q).length=q.length+1:=eq
      omega
    | var j=>
      have e:(names q).length=q.length:=Nat.succ.inj eq
      exact congrArg (List.cons (.var j)) (ih e)
/-- No assumed grammar, string encoding, precomputed renaming or upper bound on length.
An actual source-pattern variable with four occurrences consumes the full excess budget. -/
theorem all_original_four_occurrences (q:List (Sym Bool))(x:Nat)(he:excess q=3)
    (hx:q.count (.var x)=4):E3AllLengths.bound q:=by
  have c : (names q).count x=4 :=(name_count q x).trans hx
  have low:3≤(names q).length-(patVars q).card:=by
    rw [←name_vars q];exact (four_lowers x (names q) c).1
  have len:=name_length q
  unfold excess at he
  have eq:(names q).length=q.length:=by omega
  have hm : excess (sy (names q))=3:=by
    unfold excess;rw [name_vars];simpa only [sy,List.length_map,eq] using he
  exact (restore q eq) ▸ by_variable_count (names q) x c hm
end E3UncappedFour
