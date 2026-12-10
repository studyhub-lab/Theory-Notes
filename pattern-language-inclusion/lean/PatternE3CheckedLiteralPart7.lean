import PatternE3OnePublishedResidual
import PatternE3TwoPairRepG68P0
import PatternE3TwoPairRepG68P1
import PatternE3TwoPairRepG68P2
import PatternE3TwoPairRepG71P0
import PatternE3TwoPairRepG71P1
import PatternE3TwoPairRepG71P2
import PatternE3TwoPairRepG71P3
import PatternE3TwoPairRepG71P4
namespace E3FinalBank
open E3TwoPairFinite E3TwoPairMirror
theorem gap63(p:Fin 5)(m:Fin 3)(hr:representative p 63=true):E3AllLengths.bound (source p m 63):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 63 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 63 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 63 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 63 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 63 ≠ true) hr)
theorem gap64(p:Fin 5)(m:Fin 3)(hr:representative p 64=true):E3AllLengths.bound (source p m 64):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 64 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 64 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 64 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 64 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 64 ≠ true) hr)
theorem gap65(p:Fin 5)(m:Fin 3)(hr:representative p 65=true):E3AllLengths.bound (source p m 65):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 65 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 65 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 65 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 65 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 65 ≠ true) hr)
theorem gap66(p:Fin 5)(m:Fin 3)(hr:representative p 66=true):E3AllLengths.bound (source p m 66):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 66 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 66 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 66 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 66 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 66 ≠ true) hr)
theorem gap67(p:Fin 5)(m:Fin 3)(hr:representative p 67=true):E3AllLengths.bound (source p m 67):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 67 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 67 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 67 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 67 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 67 ≠ true) hr)
theorem gap68(p:Fin 5)(m:Fin 3)(hr:representative p 68=true):E3AllLengths.bound (source p m 68):=by
 fin_cases p
 · exact rep_g68_p0 m
 · exact rep_g68_p1 m
 · exact rep_g68_p2 m
 · exact False.elim ((by decide : representative 3 68 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 68 ≠ true) hr)
theorem gap69(p:Fin 5)(m:Fin 3)(hr:representative p 69=true):E3AllLengths.bound (source p m 69):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 69 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 69 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 69 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 69 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 69 ≠ true) hr)
theorem gap70(p:Fin 5)(m:Fin 3)(hr:representative p 70=true):E3AllLengths.bound (source p m 70):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 70 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 70 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 70 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 70 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 70 ≠ true) hr)
theorem gap71(p:Fin 5)(m:Fin 3)(hr:representative p 71=true):E3AllLengths.bound (source p m 71):=by
 fin_cases p
 · exact rep_g71_p0 m
 · exact rep_g71_p1 m
 · exact rep_g71_p2 m
 · exact rep_g71_p3 m
 · exact rep_g71_p4 m
end E3FinalBank
