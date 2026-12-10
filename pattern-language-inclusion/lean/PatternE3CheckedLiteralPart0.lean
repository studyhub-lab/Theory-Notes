import PatternE3OnePublishedResidual
import PatternE3TwoPairRepG1P0
import PatternE3TwoPairRepG1P1
import PatternE3TwoPairRepG1P2
import PatternE3TwoPairRepG1P3
import PatternE3TwoPairRepG1P4
import PatternE3TwoPairRepG2P0
import PatternE3TwoPairRepG2P1
import PatternE3TwoPairRepG2P2
import PatternE3TwoPairRepG2P3
import PatternE3TwoPairRepG2P4
import PatternE3TwoPairRepG3P0
import PatternE3TwoPairRepG3P1
import PatternE3TwoPairRepG3P2
import PatternE3TwoPairRepG3P3
import PatternE3TwoPairRepG3P4
import PatternE3TwoPairRepG4P0
import PatternE3TwoPairRepG4P1
import PatternE3TwoPairRepG4P2
import PatternE3TwoPairRepG4P3
import PatternE3TwoPairRepG4P4
import PatternE3TwoPairRepG5P0
import PatternE3TwoPairRepG5P1
import PatternE3TwoPairRepG5P2
import PatternE3TwoPairRepG5P3
import PatternE3TwoPairRepG5P4
import PatternE3TwoPairRepG6P0
import PatternE3TwoPairRepG6P1
import PatternE3TwoPairRepG6P2
import PatternE3TwoPairRepG6P3
import PatternE3TwoPairRepG6P4
import PatternE3TwoPairRepG7P0
import PatternE3TwoPairRepG7P1
import PatternE3TwoPairRepG7P2
import PatternE3TwoPairRepG7P3
import PatternE3TwoPairRepG7P4
import PatternE3TwoPairRepG8P0
import PatternE3TwoPairRepG8P1
import PatternE3TwoPairRepG8P2
import PatternE3TwoPairRepG8P3
import PatternE3TwoPairRepG8P4
namespace E3FinalBank
open E3TwoPairFinite E3TwoPairMirror
theorem gap0(p:Fin 5)(m:Fin 3)(hr:representative p 0=true):E3AllLengths.bound (source p m 0):=by
 exact all_orders_gap0 p m
theorem gap1(p:Fin 5)(m:Fin 3)(hr:representative p 1=true):E3AllLengths.bound (source p m 1):=by
 fin_cases p
 · exact rep_g1_p0 m
 · exact rep_g1_p1 m
 · exact rep_g1_p2 m
 · exact rep_g1_p3 m
 · exact rep_g1_p4 m
theorem gap2(p:Fin 5)(m:Fin 3)(hr:representative p 2=true):E3AllLengths.bound (source p m 2):=by
 fin_cases p
 · exact rep_g2_p0 m
 · exact rep_g2_p1 m
 · exact rep_g2_p2 m
 · exact rep_g2_p3 m
 · exact rep_g2_p4 m
theorem gap3(p:Fin 5)(m:Fin 3)(hr:representative p 3=true):E3AllLengths.bound (source p m 3):=by
 fin_cases p
 · exact rep_g3_p0 m
 · exact rep_g3_p1 m
 · exact rep_g3_p2 m
 · exact rep_g3_p3 m
 · exact rep_g3_p4 m
theorem gap4(p:Fin 5)(m:Fin 3)(hr:representative p 4=true):E3AllLengths.bound (source p m 4):=by
 fin_cases p
 · exact rep_g4_p0 m
 · exact rep_g4_p1 m
 · exact rep_g4_p2 m
 · exact rep_g4_p3 m
 · exact rep_g4_p4 m
theorem gap5(p:Fin 5)(m:Fin 3)(hr:representative p 5=true):E3AllLengths.bound (source p m 5):=by
 fin_cases p
 · exact rep_g5_p0 m
 · exact rep_g5_p1 m
 · exact rep_g5_p2 m
 · exact rep_g5_p3 m
 · exact rep_g5_p4 m
theorem gap6(p:Fin 5)(m:Fin 3)(hr:representative p 6=true):E3AllLengths.bound (source p m 6):=by
 fin_cases p
 · exact rep_g6_p0 m
 · exact rep_g6_p1 m
 · exact rep_g6_p2 m
 · exact rep_g6_p3 m
 · exact rep_g6_p4 m
theorem gap7(p:Fin 5)(m:Fin 3)(hr:representative p 7=true):E3AllLengths.bound (source p m 7):=by
 fin_cases p
 · exact rep_g7_p0 m
 · exact rep_g7_p1 m
 · exact rep_g7_p2 m
 · exact rep_g7_p3 m
 · exact rep_g7_p4 m
theorem gap8(p:Fin 5)(m:Fin 3)(hr:representative p 8=true):E3AllLengths.bound (source p m 8):=by
 fin_cases p
 · exact rep_g8_p0 m
 · exact rep_g8_p1 m
 · exact rep_g8_p2 m
 · exact rep_g8_p3 m
 · exact rep_g8_p4 m
end E3FinalBank
