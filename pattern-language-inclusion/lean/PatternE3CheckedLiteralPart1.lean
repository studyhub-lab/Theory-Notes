import PatternE3OnePublishedResidual
import PatternE3TwoPairRepG10P0
import PatternE3TwoPairRepG10P1
import PatternE3TwoPairRepG10P2
import PatternE3TwoPairRepG10P3
import PatternE3TwoPairRepG10P4
import PatternE3TwoPairRepG11P0
import PatternE3TwoPairRepG11P1
import PatternE3TwoPairRepG11P2
import PatternE3TwoPairRepG11P3
import PatternE3TwoPairRepG11P4
import PatternE3TwoPairRepG12P0
import PatternE3TwoPairRepG12P1
import PatternE3TwoPairRepG12P2
import PatternE3TwoPairRepG13P0
import PatternE3TwoPairRepG13P1
import PatternE3TwoPairRepG13P2
import PatternE3TwoPairRepG13P3
import PatternE3TwoPairRepG13P4
import PatternE3TwoPairRepG14P0
import PatternE3TwoPairRepG14P1
import PatternE3TwoPairRepG14P2
import PatternE3TwoPairRepG14P3
import PatternE3TwoPairRepG14P4
import PatternE3TwoPairRepG15P0
import PatternE3TwoPairRepG15P1
import PatternE3TwoPairRepG15P2
import PatternE3TwoPairRepG15P3
import PatternE3TwoPairRepG15P4
import PatternE3TwoPairRepG16P0
import PatternE3TwoPairRepG16P1
import PatternE3TwoPairRepG16P2
import PatternE3TwoPairRepG16P3
import PatternE3TwoPairRepG16P4
import PatternE3TwoPairRepG17P0
import PatternE3TwoPairRepG17P1
import PatternE3TwoPairRepG17P2
import PatternE3TwoPairRepG17P3
import PatternE3TwoPairRepG17P4
namespace E3FinalBank
open E3TwoPairFinite E3TwoPairMirror
theorem gap9(p:Fin 5)(m:Fin 3)(hr:representative p 9=true):E3AllLengths.bound (source p m 9):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 9 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 9 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 9 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 9 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 9 ≠ true) hr)
theorem gap10(p:Fin 5)(m:Fin 3)(hr:representative p 10=true):E3AllLengths.bound (source p m 10):=by
 fin_cases p
 · exact rep_g10_p0 m
 · exact rep_g10_p1 m
 · exact rep_g10_p2 m
 · exact rep_g10_p3 m
 · exact rep_g10_p4 m
theorem gap11(p:Fin 5)(m:Fin 3)(hr:representative p 11=true):E3AllLengths.bound (source p m 11):=by
 fin_cases p
 · exact rep_g11_p0 m
 · exact rep_g11_p1 m
 · exact rep_g11_p2 m
 · exact rep_g11_p3 m
 · exact rep_g11_p4 m
theorem gap12(p:Fin 5)(m:Fin 3)(hr:representative p 12=true):E3AllLengths.bound (source p m 12):=by
 fin_cases p
 · exact rep_g12_p0 m
 · exact rep_g12_p1 m
 · exact rep_g12_p2 m
 · exact False.elim ((by decide : representative 3 12 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 12 ≠ true) hr)
theorem gap13(p:Fin 5)(m:Fin 3)(hr:representative p 13=true):E3AllLengths.bound (source p m 13):=by
 fin_cases p
 · exact rep_g13_p0 m
 · exact rep_g13_p1 m
 · exact rep_g13_p2 m
 · exact rep_g13_p3 m
 · exact rep_g13_p4 m
theorem gap14(p:Fin 5)(m:Fin 3)(hr:representative p 14=true):E3AllLengths.bound (source p m 14):=by
 fin_cases p
 · exact rep_g14_p0 m
 · exact rep_g14_p1 m
 · exact rep_g14_p2 m
 · exact rep_g14_p3 m
 · exact rep_g14_p4 m
theorem gap15(p:Fin 5)(m:Fin 3)(hr:representative p 15=true):E3AllLengths.bound (source p m 15):=by
 fin_cases p
 · exact rep_g15_p0 m
 · exact rep_g15_p1 m
 · exact rep_g15_p2 m
 · exact rep_g15_p3 m
 · exact rep_g15_p4 m
theorem gap16(p:Fin 5)(m:Fin 3)(hr:representative p 16=true):E3AllLengths.bound (source p m 16):=by
 fin_cases p
 · exact rep_g16_p0 m
 · exact rep_g16_p1 m
 · exact rep_g16_p2 m
 · exact rep_g16_p3 m
 · exact rep_g16_p4 m
theorem gap17(p:Fin 5)(m:Fin 3)(hr:representative p 17=true):E3AllLengths.bound (source p m 17):=by
 fin_cases p
 · exact rep_g17_p0 m
 · exact rep_g17_p1 m
 · exact rep_g17_p2 m
 · exact rep_g17_p3 m
 · exact rep_g17_p4 m
end E3FinalBank
