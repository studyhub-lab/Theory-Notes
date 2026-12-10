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
import PatternE3TwoPairRepG10P0
import PatternE3TwoPairRepG10P1
import PatternE3TwoPairRepG10P2
import PatternE3TwoPairRepG10P3
import PatternE3TwoPairRepG10P4
import PatternE3TwoPairAllOrders
import PatternE3TwoPairHeavyInteriors
import PatternE3ExactResidualTransfer
namespace E3OnePublished
open PatlangInclusionDepth E3TwoPairFinite E3TwoPairMirror E3OriginalResidual
def doneCodes:List (Fin 81):=[0,80,1,2,3,4,5,6,7,8,10]
def Remaining:Prop:=∀p m g,representative p g=true → g∉doneCodes → E3AllLengths.bound (source p m g)
set_option maxRecDepth 60000
theorem residual_size:(E3PairRaw.representatives.filter (fun e=> !doneCodes.contains e.2)).length*3=468:=by decide
theorem certified1(p:Fin 5)(m:Fin 3):E3AllLengths.bound (source p m 1):=by
 fin_cases p
 · exact rep_g1_p0 m
 · exact rep_g1_p1 m
 · exact rep_g1_p2 m
 · exact rep_g1_p3 m
 · exact rep_g1_p4 m
theorem certified2(p:Fin 5)(m:Fin 3):E3AllLengths.bound (source p m 2):=by
 fin_cases p
 · exact rep_g2_p0 m
 · exact rep_g2_p1 m
 · exact rep_g2_p2 m
 · exact rep_g2_p3 m
 · exact rep_g2_p4 m
theorem certified3(p:Fin 5)(m:Fin 3):E3AllLengths.bound (source p m 3):=by
 fin_cases p
 · exact rep_g3_p0 m
 · exact rep_g3_p1 m
 · exact rep_g3_p2 m
 · exact rep_g3_p3 m
 · exact rep_g3_p4 m
theorem certified4(p:Fin 5)(m:Fin 3):E3AllLengths.bound (source p m 4):=by
 fin_cases p
 · exact rep_g4_p0 m
 · exact rep_g4_p1 m
 · exact rep_g4_p2 m
 · exact rep_g4_p3 m
 · exact rep_g4_p4 m
theorem certified5(p:Fin 5)(m:Fin 3):E3AllLengths.bound (source p m 5):=by
 fin_cases p
 · exact rep_g5_p0 m
 · exact rep_g5_p1 m
 · exact rep_g5_p2 m
 · exact rep_g5_p3 m
 · exact rep_g5_p4 m
theorem certified6(p:Fin 5)(m:Fin 3):E3AllLengths.bound (source p m 6):=by
 fin_cases p
 · exact rep_g6_p0 m
 · exact rep_g6_p1 m
 · exact rep_g6_p2 m
 · exact rep_g6_p3 m
 · exact rep_g6_p4 m
theorem certified7(p:Fin 5)(m:Fin 3):E3AllLengths.bound (source p m 7):=by
 fin_cases p
 · exact rep_g7_p0 m
 · exact rep_g7_p1 m
 · exact rep_g7_p2 m
 · exact rep_g7_p3 m
 · exact rep_g7_p4 m
theorem certified8(p:Fin 5)(m:Fin 3):E3AllLengths.bound (source p m 8):=by
 fin_cases p
 · exact rep_g8_p0 m
 · exact rep_g8_p1 m
 · exact rep_g8_p2 m
 · exact rep_g8_p3 m
 · exact rep_g8_p4 m
theorem certified10(p:Fin 5)(m:Fin 3):E3AllLengths.bound (source p m 10):=by
 fin_cases p
 · exact rep_g10_p0 m
 · exact rep_g10_p1 m
 · exact rep_g10_p2 m
 · exact rep_g10_p3 m
 · exact rep_g10_p4 m
theorem one_keys (H:Remaining):OneKeys:=by
 intro p m g hg
 by_cases h:g∈doneCodes
 · simp only [doneCodes,List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact all_orders_gap0 p m
   · exact E3PairCapped.all_top p m
   · exact certified1 p m
   · exact certified2 p m
   · exact certified3 p m
   · exact certified4 p m
   · exact certified5 p m
   · exact certified6 p m
   · exact certified7 p m
   · exact certified8 p m
   · exact certified10 p m
 · exact H p m g hg h
end E3OnePublished
