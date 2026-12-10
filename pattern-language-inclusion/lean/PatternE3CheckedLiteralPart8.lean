import PatternE3OnePublishedResidual
namespace E3FinalBank
open E3TwoPairFinite E3TwoPairMirror
theorem gap72(p:Fin 5)(m:Fin 3)(hr:representative p 72=true):E3AllLengths.bound (source p m 72):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 72 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 72 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 72 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 72 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 72 ≠ true) hr)
theorem gap73(p:Fin 5)(m:Fin 3)(hr:representative p 73=true):E3AllLengths.bound (source p m 73):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 73 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 73 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 73 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 73 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 73 ≠ true) hr)
theorem gap74(p:Fin 5)(m:Fin 3)(hr:representative p 74=true):E3AllLengths.bound (source p m 74):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 74 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 74 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 74 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 74 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 74 ≠ true) hr)
theorem gap75(p:Fin 5)(m:Fin 3)(hr:representative p 75=true):E3AllLengths.bound (source p m 75):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 75 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 75 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 75 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 75 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 75 ≠ true) hr)
theorem gap76(p:Fin 5)(m:Fin 3)(hr:representative p 76=true):E3AllLengths.bound (source p m 76):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 76 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 76 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 76 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 76 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 76 ≠ true) hr)
theorem gap77(p:Fin 5)(m:Fin 3)(hr:representative p 77=true):E3AllLengths.bound (source p m 77):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 77 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 77 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 77 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 77 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 77 ≠ true) hr)
theorem gap78(p:Fin 5)(m:Fin 3)(hr:representative p 78=true):E3AllLengths.bound (source p m 78):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 78 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 78 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 78 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 78 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 78 ≠ true) hr)
theorem gap79(p:Fin 5)(m:Fin 3)(hr:representative p 79=true):E3AllLengths.bound (source p m 79):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 79 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 79 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 79 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 79 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 79 ≠ true) hr)
theorem gap80(p:Fin 5)(m:Fin 3)(hr:representative p 80=true):E3AllLengths.bound (source p m 80):=by
 exact E3PairCapped.all_top p m
end E3FinalBank
