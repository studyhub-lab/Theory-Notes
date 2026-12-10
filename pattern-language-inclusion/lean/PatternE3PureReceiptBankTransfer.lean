import PatternE3PureExactSourceManifest
import PatternE3PureBasisPilot
namespace E3ExactManifest
open PatlangInclusionDepth E3PureOrbit E3PureOrders E3PureRuns E3OriginalResidual E3PureBasis
def Bank (r d:Nat)(ws:List (List Nat)):Prop:=∀i<ws.length,∀batch∈batches r i,∀g∈batch,E3AllLengths.bound (saturated r (keyAt ws i) (digits d g))
theorem digits_zero(d:Nat):digits d 0=List.replicate d 0:=by
 induction d with
 | zero=>rfl
 | succ d ih=>simp [digits,ih,List.replicate_succ]
theorem key_mem(ws:List (List Nat))(i:Nat)(hi:i<ws.length):keyAt ws i∈ws:=by
 simp [keyAt,List.getElem?_eq_getElem hi]
theorem prior2(i g:Nat)(hi:i<orders2.length)(h:prior 2 i g=true):E3AllLengths.bound (saturated 2 (keyAt orders2 i) (digits 4 g)):=by
 by_cases z:g=0
 · subst g
   have m:=key_mem _ _ hi
   have l:=all_words_valid.1 _ m
   simpa [digits_zero,l] using typed_contiguous 2 _ (Or.inl ⟨rfl,m⟩)
 · have t:i=0 ∧ g=1:=by simpa [prior,pilot,z] using h
   rcases t with ⟨rfl,rfl⟩
   exact basis_00011_1
theorem prior3(i g:Nat)(hi:i<orders3.length)(h:prior 3 i g=true):E3AllLengths.bound (saturated 3 (keyAt orders3 i) (digits 5 g)):=by
 by_cases z:g=0
 · subst g
   have m:=key_mem _ _ hi
   have l:=all_words_valid.2 _ m
   simpa [digits_zero,l] using typed_contiguous 3 _ (Or.inr ⟨rfl,m⟩)
 · have t:(i=9 ∧ g=1) ∨ (i=14 ∧ (g=121 ∨ g=242)):=by simpa [prior,pilot,z] using h
   rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
   · exact basis_012012_1
   · exact basis_012210_121
   · exact basis_012210_242
theorem keys_from_bank(r d:Nat)(ws:List (List Nat))(M:List Nat)(B:Bank r d ws)
 (old:∀i g,i<ws.length → prior r i g=true → E3AllLengths.bound (saturated r (keyAt ws i) (digits d g)))
 (partition:∀i<ws.length,tailKeys r d M i=(batches r i).flatten):Keys r d ws M:=by
 intro i hi g hg k
 by_cases h:prior r i g=true
 · exact old i g hi h
 · have m:g∈tailKeys r d M i:=by apply List.mem_filter.mpr;exact ⟨List.mem_range.mpr hg,by simp [k,h]⟩
   rw [partition i hi] at m
   obtain ⟨batch,hb,hm⟩:=List.mem_flatten.mp m
   exact B i hi batch hb g hm
theorem original_from_remaining(H:OneKeys)(B2:Bank 2 4 orders2)(B3:Bank 3 5 orders3)
 {α:Type}[DecidableEq α]{a b:α}(ne:a≠b){p q:List (Sym α)}(non:p≠[])(ex:excess q≤3)(inc:patLang α p ⊂ patLang α q):
 luoMeasure q<luoMeasure p:=by
 apply original_strict H _ _ ne non ex inc
 · exact keys_from_bank _ _ _ _ B2 prior2 (fun i h=>table2 ⟨i,h⟩)
 · exact keys_from_bank _ _ _ _ B3 prior3 (fun i h=>table3 ⟨i,h⟩)
end E3ExactManifest
