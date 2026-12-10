import PatternE3OnePublishedResidual
import PatternE3TwoPairRepG38P0
import PatternE3TwoPairRepG38P1
import PatternE3TwoPairRepG38P2
import PatternE3TwoPairRepG38P3
import PatternE3TwoPairRepG38P4
import PatternE3TwoPairRepG40P0
import PatternE3TwoPairRepG40P1
import PatternE3TwoPairRepG40P2
import PatternE3TwoPairRepG41P0
import PatternE3TwoPairRepG41P1
import PatternE3TwoPairRepG41P2
import PatternE3TwoPairRepG41P3
import PatternE3TwoPairRepG41P4
import PatternE3TwoPairRepG43P0
import PatternE3TwoPairRepG43P1
import PatternE3TwoPairRepG43P2
import PatternE3TwoPairRepG43P3
import PatternE3TwoPairRepG43P4
import PatternE3TwoPairRepG44P0
import PatternE3TwoPairRepG44P1
import PatternE3TwoPairRepG44P2
import PatternE3TwoPairRepG44P3
import PatternE3TwoPairRepG44P4
namespace E3FinalBank
open E3TwoPairFinite E3TwoPairMirror
theorem gap36(p:Fin 5)(m:Fin 3)(hr:representative p 36=true):E3AllLengths.bound (source p m 36):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 36 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 36 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 36 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 36 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 36 ≠ true) hr)
theorem gap37(p:Fin 5)(m:Fin 3)(hr:representative p 37=true):E3AllLengths.bound (source p m 37):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 37 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 37 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 37 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 37 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 37 ≠ true) hr)
theorem gap38(p:Fin 5)(m:Fin 3)(hr:representative p 38=true):E3AllLengths.bound (source p m 38):=by
 fin_cases p
 · exact rep_g38_p0 m
 · exact rep_g38_p1 m
 · exact rep_g38_p2 m
 · exact rep_g38_p3 m
 · exact rep_g38_p4 m
theorem gap39(p:Fin 5)(m:Fin 3)(hr:representative p 39=true):E3AllLengths.bound (source p m 39):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 39 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 39 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 39 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 39 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 39 ≠ true) hr)
theorem gap40(p:Fin 5)(m:Fin 3)(hr:representative p 40=true):E3AllLengths.bound (source p m 40):=by
 fin_cases p
 · exact rep_g40_p0 m
 · exact rep_g40_p1 m
 · exact rep_g40_p2 m
 · exact False.elim ((by decide : representative 3 40 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 40 ≠ true) hr)
theorem gap41(p:Fin 5)(m:Fin 3)(hr:representative p 41=true):E3AllLengths.bound (source p m 41):=by
 fin_cases p
 · exact rep_g41_p0 m
 · exact rep_g41_p1 m
 · exact rep_g41_p2 m
 · exact rep_g41_p3 m
 · exact rep_g41_p4 m
theorem gap42(p:Fin 5)(m:Fin 3)(hr:representative p 42=true):E3AllLengths.bound (source p m 42):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 42 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 42 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 42 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 42 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 42 ≠ true) hr)
theorem gap43(p:Fin 5)(m:Fin 3)(hr:representative p 43=true):E3AllLengths.bound (source p m 43):=by
 fin_cases p
 · exact rep_g43_p0 m
 · exact rep_g43_p1 m
 · exact rep_g43_p2 m
 · exact rep_g43_p3 m
 · exact rep_g43_p4 m
theorem gap44(p:Fin 5)(m:Fin 3)(hr:representative p 44=true):E3AllLengths.bound (source p m 44):=by
 fin_cases p
 · exact rep_g44_p0 m
 · exact rep_g44_p1 m
 · exact rep_g44_p2 m
 · exact rep_g44_p3 m
 · exact rep_g44_p4 m
end E3FinalBank
