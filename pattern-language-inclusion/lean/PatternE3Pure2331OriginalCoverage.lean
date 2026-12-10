import PatternE3PureOrbitStrictTransfer
import PatternE3PureOrbitPilot
import PatternE3PureOrbitRows2From1
import PatternE3PureOrbitRows2From4
import PatternE3PureOrbitRows2From7
import PatternE3PureOrbitRows3From1
import PatternE3PureOrbitRows3From4
import PatternE3PureOrbitRows3From7
import PatternE3PureOrbitRows3From10
import PatternE3PureOrbitRows3From13
namespace E3PureOrbit
open PatlangInclusionDepth E3PureRuns E3PureOrders E3OriginalResidual
theorem all_links_2:Links 2 4 orders2 reflect2:=by
 intro i hi g hg
 have i':i<10:=hi
 have g':g<81:=hg
 let j:Fin 10:=⟨i,i'⟩
 change linkTest 2 4 orders2 reflect2 j.val (⟨g,g'⟩:Fin 81).val=true
 generalize j=j';fin_cases j'
 · exact row_2_0 ⟨g,g'⟩
 · exact row_2_1 ⟨g,g'⟩
 · exact row_2_2 ⟨g,g'⟩
 · exact row_2_3 ⟨g,g'⟩
 · exact row_2_4 ⟨g,g'⟩
 · exact row_2_5 ⟨g,g'⟩
 · exact row_2_6 ⟨g,g'⟩
 · exact row_2_7 ⟨g,g'⟩
 · exact row_2_8 ⟨g,g'⟩
 · exact row_2_9 ⟨g,g'⟩
theorem all_links_3:Links 3 5 orders3 reflect3:=by
 intro i hi g hg
 have i':i<15:=hi
 have g':g<243:=hg
 let j:Fin 15:=⟨i,i'⟩
 change linkTest 3 5 orders3 reflect3 j.val (⟨g,g'⟩:Fin 243).val=true
 generalize j=j';fin_cases j'
 · exact row_3_0 ⟨g,g'⟩
 · exact row_3_1 ⟨g,g'⟩
 · exact row_3_2 ⟨g,g'⟩
 · exact row_3_3 ⟨g,g'⟩
 · exact row_3_4 ⟨g,g'⟩
 · exact row_3_5 ⟨g,g'⟩
 · exact row_3_6 ⟨g,g'⟩
 · exact row_3_7 ⟨g,g'⟩
 · exact row_3_8 ⟨g,g'⟩
 · exact row_3_9 ⟨g,g'⟩
 · exact row_3_10 ⟨g,g'⟩
 · exact row_3_11 ⟨g,g'⟩
 · exact row_3_12 ⟨g,g'⟩
 · exact row_3_13 ⟨g,g'⟩
 · exact row_3_14 ⟨g,g'⟩
theorem actual_original_reduction(H:OneKeys)(H2:Keys 2 4 orders2 reflect2)(H3:Keys 3 5 orders3 reflect3)
 {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p q:List (Sym α)}(non:p≠[])(ex:excess q≤3)(inc:patLang α p ⊂ patLang α q):
 luoMeasure q<luoMeasure p:=strict_of_repres H all_links_2 all_links_3 H2 H3 ne non ex inc
end E3PureOrbit