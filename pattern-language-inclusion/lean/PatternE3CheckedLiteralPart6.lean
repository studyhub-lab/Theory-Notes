import PatternE3OnePublishedResidual
import PatternE3TwoPairRepG56P0
import PatternE3TwoPairRepG56P1
import PatternE3TwoPairRepG56P2
import PatternE3TwoPairRepG59P0
import PatternE3TwoPairRepG59P1
import PatternE3TwoPairRepG59P2
import PatternE3TwoPairRepG59P3
import PatternE3TwoPairRepG59P4
import PatternE3TwoPairRepG62P0
import PatternE3TwoPairRepG62P1
import PatternE3TwoPairRepG62P2
import PatternE3TwoPairRepG62P3
import PatternE3TwoPairRepG62P4
namespace E3FinalBank
open E3TwoPairFinite E3TwoPairMirror
theorem gap54(p:Fin 5)(m:Fin 3)(hr:representative p 54=true):E3AllLengths.bound (source p m 54):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 54 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 54 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 54 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 54 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 54 ≠ true) hr)
theorem gap55(p:Fin 5)(m:Fin 3)(hr:representative p 55=true):E3AllLengths.bound (source p m 55):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 55 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 55 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 55 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 55 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 55 ≠ true) hr)
theorem gap56(p:Fin 5)(m:Fin 3)(hr:representative p 56=true):E3AllLengths.bound (source p m 56):=by
 fin_cases p
 · exact rep_g56_p0 m
 · exact rep_g56_p1 m
 · exact rep_g56_p2 m
 · exact False.elim ((by decide : representative 3 56 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 56 ≠ true) hr)
theorem gap57(p:Fin 5)(m:Fin 3)(hr:representative p 57=true):E3AllLengths.bound (source p m 57):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 57 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 57 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 57 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 57 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 57 ≠ true) hr)
theorem gap58(p:Fin 5)(m:Fin 3)(hr:representative p 58=true):E3AllLengths.bound (source p m 58):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 58 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 58 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 58 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 58 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 58 ≠ true) hr)
theorem gap59(p:Fin 5)(m:Fin 3)(hr:representative p 59=true):E3AllLengths.bound (source p m 59):=by
 fin_cases p
 · exact rep_g59_p0 m
 · exact rep_g59_p1 m
 · exact rep_g59_p2 m
 · exact rep_g59_p3 m
 · exact rep_g59_p4 m
theorem gap60(p:Fin 5)(m:Fin 3)(hr:representative p 60=true):E3AllLengths.bound (source p m 60):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 60 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 60 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 60 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 60 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 60 ≠ true) hr)
theorem gap61(p:Fin 5)(m:Fin 3)(hr:representative p 61=true):E3AllLengths.bound (source p m 61):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 61 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 61 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 61 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 61 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 61 ≠ true) hr)
theorem gap62(p:Fin 5)(m:Fin 3)(hr:representative p 62=true):E3AllLengths.bound (source p m 62):=by
 fin_cases p
 · exact rep_g62_p0 m
 · exact rep_g62_p1 m
 · exact rep_g62_p2 m
 · exact rep_g62_p3 m
 · exact rep_g62_p4 m
end E3FinalBank
