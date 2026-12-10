import PatternE3CheckedW00011
import PatternE3CheckedW00101
import PatternE3CheckedW00110
import PatternE3CheckedW01001
import PatternE3CheckedW01010
import PatternE3CheckedW01100
import PatternE3CheckedW10001
import PatternE3CheckedW10010
import PatternE3CheckedW10100
import PatternE3CheckedW11000
namespace E3FinalBank
open E3ExactManifest E3PureOrbit E3PureOrders E3PureRuns
theorem bank2:Bank 2 4 orders2:=by
 have W:∀j:Fin 10,∀b∈batches 2 j.val,∀g∈b,E3AllLengths.bound (saturated 2 (keyAt orders2 j.val) (digits 4 g)):=by
  intro j;fin_cases j
  · exact row_00011
  · exact row_00101
  · exact row_00110
  · exact row_01001
  · exact row_01010
  · exact row_01100
  · exact row_10001
  · exact row_10010
  · exact row_10100
  · exact row_11000
 intro i h;exact W ⟨i,h⟩
end E3FinalBank
