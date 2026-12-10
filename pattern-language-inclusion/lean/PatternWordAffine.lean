import PatlangInclusionDepth.DeltaOneAllExcess
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.ZMod.Basic

namespace N12WordAffine
open PatlangInclusionDepth
noncomputable section

def bitVal (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bitVal_inj : Function.Injective bitVal := by
  intro a b; cases a <;> cases b <;> decide

theorem bitVal_xor3 (a b c : Bool) :
    bitVal (xor3 a b c) = bitVal a - bitVal b + bitVal c := by
  cases a <;> cases b <;> cases c <;> decide

def coord (n : Nat) (w : List Bool) (i : Fin n) : ZMod 2 := bitVal (getBit i.val w)

theorem coord_inj {n : Nat} {u v : List Bool} (hu : u.length = n) (hv : v.length = n)
    (he : coord n u = coord n v) : u = v := by
  apply eq_of_length_eq_of_getBit_eq u v (hu.trans hv.symm)
  intro i hi
  exact bitVal_inj (congrFun he ⟨i,by omega⟩)

theorem coord_zip {n : Nat} {u v w : List Bool}
    (hu : u.length = n) (hv : v.length = n) (hw : w.length = n) :
    coord n (zipXor3 u v w) = coord n u - coord n v + coord n w := by
  funext i
  change bitVal (getBit i.val (zipXor3 u v w)) = bitVal (getBit i.val u) - bitVal (getBit i.val v) + bitVal (getBit i.val w)
  rw [getBit_zipXor3 i.val u v w (hu.trans hv.symm) (hv.trans hw.symm) (by omega), bitVal_xor3]

/-- No new points are introduced by taking the affine interpretation. In particular
the abstract F₂-flat used in the rank argument is not merely an outer relaxation. -/
def wordFlat (n : Nat) (A : Finset (List Bool)) (len : ∀ w ∈ A, w.length=n)
    (hx : IsXor3Closed A) : AffineSubspace (ZMod 2) (Fin n → ZMod 2) where
  carrier := {v | ∃ w ∈ A, coord n w = v}
  smul_vsub_vadd_mem c := by
    rintro _ _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    have h2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    rcases h2 c with rfl | rfl
    · exact ⟨w,hw,by simp⟩
    · refine ⟨zipXor3 u v w,hx u hu v hv w hw,?_⟩
      simpa using coord_zip (len u hu) (len v hv) (len w hw)

theorem mem_wordFlat_iff (n : Nat) (A : Finset (List Bool)) (len : ∀ w ∈ A,w.length=n)
    (hx : IsXor3Closed A) (v : Fin n → ZMod 2) :
    v ∈ wordFlat n A len hx ↔ ∃ w ∈ A,coord n w = v := Iff.rfl

def wordEquiv (n : Nat) (A : Finset (List Bool)) (len : ∀ w ∈ A,w.length=n)
    (hx : IsXor3Closed A) : A ≃ (wordFlat n A len hx) := by
  let f : A → (wordFlat n A len hx) := fun w => ⟨coord n w,⟨w,w.property,rfl⟩⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro a b he
    exact Subtype.ext (coord_inj (len a a.property) (len b b.property) (congrArg Subtype.val he))
  · intro v
    rcases v.property with ⟨w,hw,he⟩
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩

theorem exact_flat_card (n : Nat) (A : Finset (List Bool)) (len : ∀ w ∈ A,w.length=n)
    (hx : IsXor3Closed A) (hne : A.Nonempty) :
    A.card = 2 ^ Module.finrank (ZMod 2) (wordFlat n A len hx).direction := by
  classical
  let F := wordFlat n A len hx
  let e : A ≃ F := wordEquiv n A len hx
  obtain ⟨w,hw⟩ := hne
  let base : F := e ⟨w,hw⟩
  letI : Nonempty F := ⟨base⟩
  let trs : F.direction ≃ F := Equiv.vaddConst base
  have h₁ : Nat.card A = Nat.card F := Nat.card_congr e
  have h₂ : Nat.card F.direction = Nat.card F := Nat.card_congr trs
  have h₃ := Module.natCard_eq_pow_finrank (K:=ZMod 2) (V:=F.direction)
  have ht : Nat.card (ZMod 2) = 2 := by simp [Nat.card_eq_fintype_card]
  rw [ht] at h₃
  have hc : Nat.card A = A.card := by simp
  exact hc.symm.trans (h₁.trans (h₂.symm.trans h₃))
end
end N12WordAffine
