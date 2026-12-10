import PatternOriginalAllExcessThree

open PatlangInclusionDepth

example {α : Type} [DecidableEq α] {a b : α} (ne : a ≠ b)
    {p q : List (Sym α)} (non : p ≠ []) (bounded : excess q ≤ 3)
    (inc : patLang α p ⊂ patLang α q) : luoMeasure q < luoMeasure p :=
  E3CompleteOriginal.all_upper_excess_at_most_three ne non bounded inc

#print axioms E3CompleteOriginal.all_upper_excess_at_most_three
