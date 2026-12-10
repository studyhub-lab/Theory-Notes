import PatternE3PureOrderTransport
import PatternE3PureSaturatedAllRaw
import PatternE3PureContiguousCertificates
namespace E3PureOrders
open PatlangInclusionDepth E3GapWeave E3PureRuns E3OriginalResidual
def ShapeKeys:Prop:=∀(r:Nat)(w mid:List Nat),((r=2 ∧ w∈orders2) ∨ (r=3 ∧ w∈orders3)) →
 mid.length+1=w.length → (∀j∈mid,j≤2) → E3AllLengths.bound (saturated r w mid)
theorem saturated_of_shapes(H:ShapeKeys):SaturatedKeys:=by
 intro r w mid kind lw lm bw bm
 rcases all_orders r w kind lw bw with ⟨rfl,h⟩|⟨rfl,p,hp,hw⟩
 · exact H 2 w mid (Or.inl ⟨rfl,h⟩) lm bm
 · apply (original_permutation p w mid hp bw).mp
   exact H 3 (w.map (decode p)) mid (Or.inr ⟨rfl,hw⟩) (by simpa using lm) bm
theorem actual_of_shapes(H:OneKeys)(P:ShapeKeys)(q:List (Sym Bool))(e:excess q=3):
 E3AllLengths.bound q:=all_of_saturated_keys H (saturated_of_shapes P) q e
theorem typed_contiguous(r:Nat)(w:List Nat)(c:(r=2 ∧ w∈orders2) ∨ (r=3 ∧ w∈orders3)):
 E3AllLengths.bound (saturated r w (List.replicate (w.length-1) 0)):=by
 rcases c with ⟨rfl,h⟩|⟨rfl,h⟩
 · simp only [orders2,List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact E3PureContiguous.word_00011
   · exact E3PureContiguous.word_00101
   · exact E3PureContiguous.word_00110
   · exact E3PureContiguous.word_01001
   · exact E3PureContiguous.word_01010
   · exact E3PureContiguous.word_01100
   · exact E3PureContiguous.word_10001
   · exact E3PureContiguous.word_10010
   · exact E3PureContiguous.word_10100
   · exact E3PureContiguous.word_11000
 · simp only [orders3,List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
   · exact E3PureContiguous.word_001122
   · exact E3PureContiguous.word_001212
   · exact E3PureContiguous.word_001221
   · exact E3PureContiguous.word_010122
   · exact E3PureContiguous.word_010212
   · exact E3PureContiguous.word_010221
   · exact E3PureContiguous.word_011022
   · exact E3PureContiguous.word_011202
   · exact E3PureContiguous.word_011220
   · exact E3PureContiguous.word_012012
   · exact E3PureContiguous.word_012021
   · exact E3PureContiguous.word_012102
   · exact E3PureContiguous.word_012120
   · exact E3PureContiguous.word_012201
   · exact E3PureContiguous.word_012210
theorem all_contiguous(r:Nat)(w:List Nat)(kind:coreType r w)(len:w.length=r+3)(bw:∀j∈w,j<r):
 E3AllLengths.bound (saturated r w (List.replicate (w.length-1) 0)):=by
 rcases all_orders r w kind len bw with ⟨rfl,h⟩|⟨rfl,p,hp,hw⟩
 · exact typed_contiguous 2 w (Or.inl ⟨rfl,h⟩)
 · apply (original_permutation p w _ hp bw).mp
   simpa using typed_contiguous 3 (w.map (decode p)) (Or.inr ⟨rfl,hw⟩)
end E3PureOrders