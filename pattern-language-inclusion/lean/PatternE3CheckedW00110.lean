import PatternE3PureProofW00110B0
import PatternE3PureProofW00110B1
import PatternE3PureProofW00110B2
import PatternE3PureProofW00110B3
import PatternE3PureReceiptBankTransfer
namespace E3FinalBank
open E3ExactManifest E3PureOrbit E3PureRuns E3PureBasis
theorem row_00110 (batch:List Nat)(hb:batch∈batches 2 2)(g:Nat)(hg:g∈batch):
 E3AllLengths.bound (saturated 2 [0,0,1,1,0] (digits 4 g)):=by
 change batch∈([[1,2,3,4,5,6,7,8,10,11,12,13],[14,15,16,17,19,20,22,23,24,25,26,28],[29,31,32,34,35,38,40,41,43,44,47,50],[52,53,56,59,62,68,71,80]]:List (List Nat)) at hb
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
 rcases hb with rfl|rfl|rfl|rfl
 · exact dispatch_00110_0 g hg
 · exact dispatch_00110_1 g hg
 · exact dispatch_00110_2 g hg
 · exact dispatch_00110_3 g hg
end E3FinalBank
