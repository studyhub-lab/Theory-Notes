import PatternE3PureOrbitDispatch
import PatternE3PureAllTwentyFiveShapes
namespace E3PureOrbit
open PatlangInclusionDepth E3PureRuns E3PureOrders E3OriginalResidual
def Links(r d:Nat)(ws:List (List Nat))(M:List Nat):Prop:=∀i<ws.length,∀g<3^d,linkTest r d ws M i g=true
theorem all_words_valid : (∀w∈orders2,w.length=5) ∧ (∀w∈orders3,w.length=6) :=by
 constructor
 · intro w h;simp only [orders2,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
 · intro w h;simp only [orders3,List.mem_cons,List.not_mem_nil,or_false] at h;rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
theorem all_shapes(C2:Links 2 4 orders2 reflect2)(C3:Links 3 5 orders3 reflect3)
 (H2:Keys 2 4 orders2 reflect2)(H3:Keys 3 5 orders3 reflect3):ShapeKeys:=by
 intro r w mid c len b
 rcases c with ⟨rfl,hw⟩|⟨rfl,hw⟩
 · have l:mid.length=4:=by have h:=all_words_valid.1 _ hw;omega
   exact dispatched 2 4 orders2 reflect2 H2 C2 w mid hw l b
 · have l:mid.length=5:=by have h:=all_words_valid.2 _ hw;omega
   exact dispatched 3 5 orders3 reflect3 H3 C3 w mid hw l b
theorem strict_of_repres(H:OneKeys)(C2:Links 2 4 orders2 reflect2)(C3:Links 3 5 orders3 reflect3)
 (H2:Keys 2 4 orders2 reflect2)(H3:Keys 3 5 orders3 reflect3)
 {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p q:List (Sym α)}(non:p≠[])(ex:excess q≤3)(inc:patLang α p ⊂ patLang α q):
 luoMeasure q<luoMeasure p:=by
 apply original_strict_inclusion H _ ne non ex inc
 intro s _ _ h e rest
 exact original_pure (profileKeys_of_saturated (saturated_of_shapes (all_shapes C2 C3 H2 H3))) s h e rest
end E3PureOrbit