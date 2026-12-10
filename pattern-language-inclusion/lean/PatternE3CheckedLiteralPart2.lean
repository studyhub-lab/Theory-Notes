import PatternE3OnePublishedResidual
import PatternE3TwoPairRepG19P0
import PatternE3TwoPairRepG19P1
import PatternE3TwoPairRepG19P2
import PatternE3TwoPairRepG19P3
import PatternE3TwoPairRepG19P4
import PatternE3TwoPairRepG20P0
import PatternE3TwoPairRepG20P1
import PatternE3TwoPairRepG20P2
import PatternE3TwoPairRepG20P3
import PatternE3TwoPairRepG20P4
import PatternE3TwoPairRepG22P0
import PatternE3TwoPairRepG22P1
import PatternE3TwoPairRepG22P2
import PatternE3TwoPairRepG22P3
import PatternE3TwoPairRepG22P4
import PatternE3TwoPairRepG23P0
import PatternE3TwoPairRepG23P1
import PatternE3TwoPairRepG23P2
import PatternE3TwoPairRepG23P3
import PatternE3TwoPairRepG23P4
import PatternE3TwoPairRepG24P0
import PatternE3TwoPairRepG24P1
import PatternE3TwoPairRepG24P2
import PatternE3TwoPairRepG25P0
import PatternE3TwoPairRepG25P1
import PatternE3TwoPairRepG25P2
import PatternE3TwoPairRepG25P3
import PatternE3TwoPairRepG25P4
import PatternE3TwoPairRepG26P0
import PatternE3TwoPairRepG26P1
import PatternE3TwoPairRepG26P2
import PatternE3TwoPairRepG26P3
import PatternE3TwoPairRepG26P4
namespace E3FinalBank
open E3TwoPairFinite E3TwoPairMirror
theorem gap18(p:Fin 5)(m:Fin 3)(hr:representative p 18=true):E3AllLengths.bound (source p m 18):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 18 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 18 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 18 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 18 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 18 ≠ true) hr)
theorem gap19(p:Fin 5)(m:Fin 3)(hr:representative p 19=true):E3AllLengths.bound (source p m 19):=by
 fin_cases p
 · exact rep_g19_p0 m
 · exact rep_g19_p1 m
 · exact rep_g19_p2 m
 · exact rep_g19_p3 m
 · exact rep_g19_p4 m
theorem gap20(p:Fin 5)(m:Fin 3)(hr:representative p 20=true):E3AllLengths.bound (source p m 20):=by
 fin_cases p
 · exact rep_g20_p0 m
 · exact rep_g20_p1 m
 · exact rep_g20_p2 m
 · exact rep_g20_p3 m
 · exact rep_g20_p4 m
theorem gap21(p:Fin 5)(m:Fin 3)(hr:representative p 21=true):E3AllLengths.bound (source p m 21):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 21 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 21 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 21 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 21 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 21 ≠ true) hr)
theorem gap22(p:Fin 5)(m:Fin 3)(hr:representative p 22=true):E3AllLengths.bound (source p m 22):=by
 fin_cases p
 · exact rep_g22_p0 m
 · exact rep_g22_p1 m
 · exact rep_g22_p2 m
 · exact rep_g22_p3 m
 · exact rep_g22_p4 m
theorem gap23(p:Fin 5)(m:Fin 3)(hr:representative p 23=true):E3AllLengths.bound (source p m 23):=by
 fin_cases p
 · exact rep_g23_p0 m
 · exact rep_g23_p1 m
 · exact rep_g23_p2 m
 · exact rep_g23_p3 m
 · exact rep_g23_p4 m
theorem gap24(p:Fin 5)(m:Fin 3)(hr:representative p 24=true):E3AllLengths.bound (source p m 24):=by
 fin_cases p
 · exact rep_g24_p0 m
 · exact rep_g24_p1 m
 · exact rep_g24_p2 m
 · exact False.elim ((by decide : representative 3 24 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 24 ≠ true) hr)
theorem gap25(p:Fin 5)(m:Fin 3)(hr:representative p 25=true):E3AllLengths.bound (source p m 25):=by
 fin_cases p
 · exact rep_g25_p0 m
 · exact rep_g25_p1 m
 · exact rep_g25_p2 m
 · exact rep_g25_p3 m
 · exact rep_g25_p4 m
theorem gap26(p:Fin 5)(m:Fin 3)(hr:representative p 26=true):E3AllLengths.bound (source p m 26):=by
 fin_cases p
 · exact rep_g26_p0 m
 · exact rep_g26_p1 m
 · exact rep_g26_p2 m
 · exact rep_g26_p3 m
 · exact rep_g26_p4 m
end E3FinalBank
