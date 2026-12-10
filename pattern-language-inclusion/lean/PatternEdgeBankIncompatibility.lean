import PatternE3AllShortPureCertificates
namespace PatternEdgeBankIncompatibility
open E3ShortPureBank
/-- The finite 'any unequal bit' test rejects every genuine class-compatible
reading, including the second bit in the unique doubled class. -/
theorem no_disagreement (o pos:List Nat)(shift:Nat→Nat)(long:Option Nat)(w:Nat)
 (H:∀ v<3,∀ h:Nat,h=0 ∨ (long=some v ∧ h=1) →
 w.testBit (pos.getD (whereFirst o v) 0+shift (whereFirst o v)+h)=
 w.testBit (pos.getD (whereLast o v) 0+shift (whereLast o v)+h)):
 bitsOK w (edges o pos shift long)=false:=by
 apply Bool.eq_false_iff.mpr
 intro r
 obtain ⟨e,he,ne⟩:= List.any_eq_true.mp r
 obtain ⟨v,iv,m⟩:=List.mem_flatMap.mp he
 have lt:=List.mem_range.mp iv
 let x:=pos.getD (whereFirst o v) 0+shift (whereFirst o v)
 let y:=pos.getD (whereLast o v) 0+shift (whereLast o v)
 have same0:w.testBit x=w.testBit y:=by simpa [x,y] using H v lt 0 (Or.inl rfl)
 by_cases L:long=some v
 · have same1:w.testBit (x+1)=w.testBit (y+1):=H v lt 1 (Or.inr ⟨L,rfl⟩)
   change e∈(if long=some v then [(x,y),(x+1,y+1)] else [(x,y)]) at m
   simp only [L,if_true,List.mem_cons,List.not_mem_nil,or_false] at m
   rcases m with rfl|rfl<;>simp_all
 · change e∈(if long=some v then [(x,y),(x+1,y+1)] else [(x,y)]) at m
   simp only [L,if_false,List.mem_singleton] at m
   subst e;simp_all
theorem masks_for_each_genuine_layout (o:List Nat)(ho:o∈canonicalOrders)(i:Nat)(hi:i<32):
 ∃a b:Nat,∀E∈scenarios o (gaps i),∀w∈[a,b,a^^^b],bitsOK w E=true:=by
 obtain ⟨a,b,good⟩:=all_certificates o ho i hi
 refine ⟨a,b,?_⟩
 intro E m w hw
 have h:=List.all_eq_true.mp good E m
 simp only [Bool.and_eq_true] at h
 simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
 rcases hw with rfl|rfl|rfl <;> tauto
end PatternEdgeBankIncompatibility
