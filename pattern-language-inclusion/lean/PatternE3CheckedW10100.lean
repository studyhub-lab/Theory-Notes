import PatternE3PureProofW10100B0
import PatternE3PureProofW10100B1
import PatternE3PureProofW10100B2
import PatternE3PureReceiptBankTransfer
namespace E3FinalBank
open E3ExactManifest E3PureOrbit E3PureRuns E3PureBasis
theorem row_10100 (batch:List Nat)(hb:batch∈batches 2 8)(g:Nat)(hg:g∈batch):
 E3AllLengths.bound (saturated 2 [1,0,1,0,0] (digits 4 g)):=by
 change batch∈([[1,2,3,4,5,6,7,8,10,11,13,14],[15,16,17,19,20,22,23,25,26,29,31,32],[34,35,38,41,43,44,47,50,53,59,62,71]]:List (List Nat)) at hb
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
 rcases hb with rfl|rfl|rfl
 · exact dispatch_10100_0 g hg
 · exact dispatch_10100_1 g hg
 · exact dispatch_10100_2 g hg
end E3FinalBank
