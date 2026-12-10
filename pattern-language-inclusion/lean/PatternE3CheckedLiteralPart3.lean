import PatternE3OnePublishedResidual
import PatternE3TwoPairRepG28P0
import PatternE3TwoPairRepG28P1
import PatternE3TwoPairRepG28P2
import PatternE3TwoPairRepG29P0
import PatternE3TwoPairRepG29P1
import PatternE3TwoPairRepG29P2
import PatternE3TwoPairRepG29P3
import PatternE3TwoPairRepG29P4
import PatternE3TwoPairRepG31P0
import PatternE3TwoPairRepG31P1
import PatternE3TwoPairRepG31P2
import PatternE3TwoPairRepG31P3
import PatternE3TwoPairRepG31P4
import PatternE3TwoPairRepG32P0
import PatternE3TwoPairRepG32P1
import PatternE3TwoPairRepG32P2
import PatternE3TwoPairRepG32P3
import PatternE3TwoPairRepG32P4
import PatternE3TwoPairRepG34P0
import PatternE3TwoPairRepG34P1
import PatternE3TwoPairRepG34P2
import PatternE3TwoPairRepG34P3
import PatternE3TwoPairRepG34P4
import PatternE3TwoPairRepG35P0
import PatternE3TwoPairRepG35P1
import PatternE3TwoPairRepG35P2
import PatternE3TwoPairRepG35P3
import PatternE3TwoPairRepG35P4
namespace E3FinalBank
open E3TwoPairFinite E3TwoPairMirror
theorem gap27(p:Fin 5)(m:Fin 3)(hr:representative p 27=true):E3AllLengths.bound (source p m 27):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 27 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 27 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 27 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 27 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 27 ≠ true) hr)
theorem gap28(p:Fin 5)(m:Fin 3)(hr:representative p 28=true):E3AllLengths.bound (source p m 28):=by
 fin_cases p
 · exact rep_g28_p0 m
 · exact rep_g28_p1 m
 · exact rep_g28_p2 m
 · exact False.elim ((by decide : representative 3 28 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 28 ≠ true) hr)
theorem gap29(p:Fin 5)(m:Fin 3)(hr:representative p 29=true):E3AllLengths.bound (source p m 29):=by
 fin_cases p
 · exact rep_g29_p0 m
 · exact rep_g29_p1 m
 · exact rep_g29_p2 m
 · exact rep_g29_p3 m
 · exact rep_g29_p4 m
theorem gap30(p:Fin 5)(m:Fin 3)(hr:representative p 30=true):E3AllLengths.bound (source p m 30):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 30 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 30 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 30 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 30 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 30 ≠ true) hr)
theorem gap31(p:Fin 5)(m:Fin 3)(hr:representative p 31=true):E3AllLengths.bound (source p m 31):=by
 fin_cases p
 · exact rep_g31_p0 m
 · exact rep_g31_p1 m
 · exact rep_g31_p2 m
 · exact rep_g31_p3 m
 · exact rep_g31_p4 m
theorem gap32(p:Fin 5)(m:Fin 3)(hr:representative p 32=true):E3AllLengths.bound (source p m 32):=by
 fin_cases p
 · exact rep_g32_p0 m
 · exact rep_g32_p1 m
 · exact rep_g32_p2 m
 · exact rep_g32_p3 m
 · exact rep_g32_p4 m
theorem gap33(p:Fin 5)(m:Fin 3)(hr:representative p 33=true):E3AllLengths.bound (source p m 33):=by
 fin_cases p
 · exact False.elim ((by decide : representative 0 33 ≠ true) hr)
 · exact False.elim ((by decide : representative 1 33 ≠ true) hr)
 · exact False.elim ((by decide : representative 2 33 ≠ true) hr)
 · exact False.elim ((by decide : representative 3 33 ≠ true) hr)
 · exact False.elim ((by decide : representative 4 33 ≠ true) hr)
theorem gap34(p:Fin 5)(m:Fin 3)(hr:representative p 34=true):E3AllLengths.bound (source p m 34):=by
 fin_cases p
 · exact rep_g34_p0 m
 · exact rep_g34_p1 m
 · exact rep_g34_p2 m
 · exact rep_g34_p3 m
 · exact rep_g34_p4 m
theorem gap35(p:Fin 5)(m:Fin 3)(hr:representative p 35=true):E3AllLengths.bound (source p m 35):=by
 fin_cases p
 · exact rep_g35_p0 m
 · exact rep_g35_p1 m
 · exact rep_g35_p2 m
 · exact rep_g35_p3 m
 · exact rep_g35_p4 m
end E3FinalBank
