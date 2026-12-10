import PatternE3OnePublishedResidual
import PatternE3TwoPairRepG47P0
import PatternE3TwoPairRepG47P1
import PatternE3TwoPairRepG47P2
import PatternE3TwoPairRepG47P3
import PatternE3TwoPairRepG47P4
import PatternE3TwoPairRepG50P0
import PatternE3TwoPairRepG50P1
import PatternE3TwoPairRepG50P2
import PatternE3TwoPairRepG50P3
import PatternE3TwoPairRepG50P4
import PatternE3TwoPairRepG52P0
import PatternE3TwoPairRepG52P1
import PatternE3TwoPairRepG52P2
import PatternE3TwoPairRepG53P0
import PatternE3TwoPairRepG53P1
import PatternE3TwoPairRepG53P2
import PatternE3TwoPairRepG53P3
import PatternE3TwoPairRepG53P4
namespace E3FinalBank
open E3TwoPairFinite E3TwoPairMirror
theorem gap45(p:Fin 5)(m:Fin 3)(hr:representative p 45=true):E3AllLengths.bound (source p m 45):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 45 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 45 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 45 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 45 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 45 ≠ true) hr)
theorem gap46(p:Fin 5)(m:Fin 3)(hr:representative p 46=true):E3AllLengths.bound (source p m 46):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 46 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 46 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 46 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 46 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 46 ≠ true) hr)
theorem gap47(p:Fin 5)(m:Fin 3)(hr:representative p 47=true):E3AllLengths.bound (source p m 47):=by
 fin_cases p
 · exact rep_g47_p0 m
 · exact rep_g47_p1 m
 · exact rep_g47_p2 m
 · exact rep_g47_p3 m
 · exact rep_g47_p4 m
theorem gap48(p:Fin 5)(m:Fin 3)(hr:representative p 48=true):E3AllLengths.bound (source p m 48):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 48 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 48 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 48 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 48 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 48 ≠ true) hr)
theorem gap49(p:Fin 5)(m:Fin 3)(hr:representative p 49=true):E3AllLengths.bound (source p m 49):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 49 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 49 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 49 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 49 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 49 ≠ true) hr)
theorem gap50(p:Fin 5)(m:Fin 3)(hr:representative p 50=true):E3AllLengths.bound (source p m 50):=by
 fin_cases p
 · exact rep_g50_p0 m
 · exact rep_g50_p1 m
 · exact rep_g50_p2 m
 · exact rep_g50_p3 m
 · exact rep_g50_p4 m
theorem gap51(p:Fin 5)(m:Fin 3)(hr:representative p 51=true):E3AllLengths.bound (source p m 51):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 51 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 51 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 51 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 51 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 51 ≠ true) hr)
theorem gap52(p:Fin 5)(m:Fin 3)(hr:representative p 52=true):E3AllLengths.bound (source p m 52):=by
 fin_cases p
 · exact rep_g52_p0 m
 · exact rep_g52_p1 m
 · exact rep_g52_p2 m
 · exact False.elim ((by decide : representative 3 52 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 52 ≠ true) hr)
theorem gap53(p:Fin 5)(m:Fin 3)(hr:representative p 53=true):E3AllLengths.bound (source p m 53):=by
 fin_cases p
 · exact rep_g53_p0 m
 · exact rep_g53_p1 m
 · exact rep_g53_p2 m
 · exact rep_g53_p3 m
 · exact rep_g53_p4 m
end E3FinalBank
